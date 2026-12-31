use std::cell::RefCell;
use std::fmt::Display;
use std::io;
use std::io::BufRead;
use std::rc::Rc;
use std::string::String;
use std::vec::Vec;

use itertools::Itertools;
use lazy_static::lazy_static;
use regex::Regex;
use rustc_hash::{FxHashMap, FxHashSet};

use crate::NamedSymbol;
use crate::bdd::{BDD, BDDEnv};
use crate::rewriter::{self, Rewriter, invalid};
use crate::stack::{MAX_DEPTH, with_deep_stack};

lazy_static! {
    static ref TOKENIZER: Regex = Regex::new(r#"(?P<symbol>!|&|=>|->|-|<=>|<=|\||\^|#|\*|\+|>=|:=|:|=|>|<|\[|\]|,|;|\(|\))|(?P<countable>\d+)|\{(?P<reference>[\w']+)\}|(?P<identifier>[\w']+)|(?P<eof>$)|(?P<comment>"[^"]*")"#).expect("Error setting-up tokenizer regex");
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SymbolicBDDToken {
    Ident(NamedSymbol),
    Countable(usize),
    Reference(String),
    And,
    Or,
    Not,
    Xor,
    Nor,
    Nand,
    Implies,
    Rewrite,
    ImpliesInv,
    Iff,
    If,
    Then,
    Else,
    Exists,
    Forall,
    Induct,
    Sum,
    Eq,
    Geq,
    Gt,
    Lt,
    OpenParen,
    CloseParen,
    OpenSquare,
    CloseSquare,
    Comma,
    False,
    True,
    LFP,
    GFP,
    Hash,
    Let,
    Assign,
    Colon,
    Type,
    Bool,
    Pi,
    Semicolon,
    Eof,
}

/// Nested applications of an associative operator with at most this many operands are solved before they are combined
/// with the rest of a list. Combining all operands one by one is slow when a small group is much simpler than its parts
/// (`examples/einstein.txt`), and solving large groups first creates large intermediate results (`examples/sudoku.txt`).
/// Values from 8 to 16 perform similarly on the examples.
const MAX_GROUP_OPERANDS: usize = 8;

/// The results of the definitions that are already evaluated
type DefinitionMemo = RefCell<FxHashMap<String, BDD<NamedSymbol>>>;

impl Display for SymbolicBDDToken {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Ident(symbol) => write!(f, "identifier `{}`", symbol.name),
            Self::Countable(value) => write!(f, "number `{value}`"),
            Self::Reference(name) => write!(f, "reference `{name}`"),
            Self::And => f.write_str("`&`"),
            Self::Or => f.write_str("`|`"),
            Self::Not => f.write_str("negation (`-` or `not`)"),
            Self::Xor => f.write_str("`^`"),
            Self::Nor => f.write_str("`nor`"),
            Self::Nand => f.write_str("`nand`"),
            Self::Implies => f.write_str("`=>`"),
            Self::Rewrite => f.write_str("`->`"),
            Self::ImpliesInv => f.write_str("`<=`"),
            Self::Iff => f.write_str("`<=>`"),
            Self::If => f.write_str("`if`"),
            Self::Then => f.write_str("`then`"),
            Self::Else => f.write_str("`else`"),
            Self::Exists => f.write_str("`exists`"),
            Self::Forall => f.write_str("`forall`"),
            Self::Induct => f.write_str("`induct`"),
            Self::Sum => f.write_str("`sum`"),
            Self::Eq => f.write_str("`=`"),
            Self::Geq => f.write_str("`>=`"),
            Self::Gt => f.write_str("`>`"),
            Self::Lt => f.write_str("`<`"),
            Self::OpenParen => f.write_str("`(`"),
            Self::CloseParen => f.write_str("`)`"),
            Self::OpenSquare => f.write_str("`[`"),
            Self::CloseSquare => f.write_str("`]`"),
            Self::Comma => f.write_str("`,`"),
            Self::False => f.write_str("`false`"),
            Self::True => f.write_str("`true`"),
            Self::LFP => f.write_str("`lfp`"),
            Self::GFP => f.write_str("`gfp`"),
            Self::Hash => f.write_str("`#`"),
            Self::Let => f.write_str("`let`"),
            Self::Assign => f.write_str("`:=`"),
            Self::Colon => f.write_str("`:`"),
            Self::Type => f.write_str("`type`"),
            Self::Bool => f.write_str("`bool`"),
            Self::Pi => f.write_str("`pi`"),
            Self::Semicolon => f.write_str("`;`"),
            Self::Eof => f.write_str("end of input"),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinaryOperator {
    And,
    Or,
    Xor,
    Nor,
    Nand,
    Implies,
    ImpliesInv,
    Iff,
    Equals,
    Rewrite,
}

impl BinaryOperator {
    /// `(a op b) op c` is equivalent to `a op (b op c)`
    pub const fn is_associative(self) -> bool {
        matches!(self, Self::And | Self::Or | Self::Xor | Self::Iff)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CountableOperator {
    AtMost,
    LessThan,
    AtLeast,
    MoreThan,
    Exactly,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum QuantifierType {
    Exists,
    Forall,
    Induction,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum DomainConstant {
    Terminal(NamedSymbol),
    Application(NamedSymbol, Vec<Self>),
}

/// The predicate of the guard `x: A` of a typed binder, which cannot be written as a name
pub fn has_type_symbol() -> NamedSymbol {
    NamedSymbol {
        name: Rc::new(":".to_string()),
        id: usize::MAX / 2 - 2,
    }
}

/// The type of types, written `type`
pub fn type_symbol() -> NamedSymbol {
    NamedSymbol {
        name: Rc::new("type".to_string()),
        id: usize::MAX / 2 - 1,
    }
}

/// The `i`-th argument of a declared symbol, a variable of the typing rules and axioms of its signature
pub fn argument_symbol(i: usize) -> NamedSymbol {
    NamedSymbol {
        name: Rc::new(format!("x{i}")),
        id: usize::MAX / 4 + i,
    }
}

impl DomainConstant {
    /// The guard `t: A`
    pub fn has_type(t: Self, ty: Self) -> Self {
        Self::Application(has_type_symbol(), vec![t, ty])
    }

    /// The term and type of a guard `t: A`
    pub fn as_guard(&self) -> Option<(&Self, &Self)> {
        match self {
            Self::Application(s, args) if *s == has_type_symbol() => match args.as_slice() {
                [t, ty] => Some((t, ty)),
                _ => None,
            },
            _ => None,
        }
    }
}

/// The type of a declared symbol: `A`, `(A1, .., An) -> B` or `pi T1, .., Tk # (A1, .., An) -> B`.
///
/// The type parameters `T` are the first arguments of an application. The result is `None` for a predicate
/// (`-> bool`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Signature {
    pub params: Vec<NamedSymbol>,
    pub args: Vec<DomainConstant>,
    pub result: Option<DomainConstant>,
}

impl Signature {
    /// The variables of an application of the declared symbol: the type parameters and one per argument
    pub fn vars(&self) -> Vec<NamedSymbol> {
        let n = self.params.len();
        self.params
            .iter()
            .cloned()
            .chain((0..self.args.len()).map(|i| argument_symbol(n + i)))
            .collect()
    }

    /// The application of `f` to the variables of the signature, with the guards of its arguments
    pub fn application(&self, f: &NamedSymbol) -> (DomainConstant, Vec<DomainConstant>) {
        let vars = self.vars();
        let application = if vars.is_empty() {
            DomainConstant::Terminal(f.clone())
        } else {
            DomainConstant::Application(
                f.clone(),
                vars.iter().cloned().map(DomainConstant::Terminal).collect(),
            )
        };
        let types = self
            .params
            .iter()
            .map(|_| DomainConstant::Terminal(type_symbol()))
            .chain(self.args.iter().cloned());
        let guards = vars
            .into_iter()
            .zip(types)
            .map(|(v, ty)| DomainConstant::has_type(DomainConstant::Terminal(v), ty))
            .collect();
        (application, guards)
    }
}

impl Display for DomainConstant {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if let Some((t, ty)) = self.as_guard() {
            return write!(f, "({t}: {ty})");
        }
        match self {
            Self::Terminal(s) => write!(f, "{}", s),
            Self::Application(s, args) => write!(f, "{}({})", s, args.iter().join(", ")),
        }
    }
}

impl Display for QuantifierType {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Exists => "exists",
            Self::Forall => "forall",
            Self::Induction => "induct",
        })
    }
}

impl Display for BinaryOperator {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::And => "&",
            Self::Or => "|",
            Self::Xor => "^",
            Self::Nor => "nor",
            Self::Nand => "nand",
            Self::Implies => "=>",
            Self::ImpliesInv => "<=",
            Self::Iff => "<=>",
            Self::Equals => "=",
            Self::Rewrite => "->",
        })
    }
}

impl Display for CountableOperator {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::AtMost => "<=",
            Self::LessThan => "<",
            Self::AtLeast => ">=",
            Self::MoreThan => ">",
            Self::Exactly => "=",
        })
    }
}

impl Display for SymbolicBDD {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::False => write!(f, "false"),
            Self::True => write!(f, "true"),
            Self::Var(v) => write!(f, "{}", v),
            Self::Not(e) => write!(f, "-({})", e),
            Self::Quantifier(q, vars, e) => write!(f, "({} {} # {})", q, vars.iter().join(", "), e),
            Self::AtomQuantifier(q, atoms, e) => {
                write!(f, "({} {} # {})", q, atoms.iter().join(", "), e)
            }
            Self::CountableConst(op, es, n) => {
                write!(f, "([{}] {} {})", es.iter().join(", "), op, n)
            }
            Self::CountableVariable(op, l, r) => write!(
                f,
                "([{}] {} [{}])",
                l.iter().join(", "),
                op,
                r.iter().join(", ")
            ),
            Self::FixedPoint(v, true, e) => write!(f, "(gfp {} # {})", v, e),
            Self::FixedPoint(v, false, e) => write!(f, "(lfp {} # {})", v, e),
            Self::Ite(c, t, e) => write!(f, "(if {} then {} else {})", c, t, e),
            Self::BinaryOp(op, l, r) => write!(f, "({} {} {})", l, op, r),
            Self::Summation(vars, e) => write!(f, "(sum {} # {})", vars.iter().join(", "), e),
            Self::RuleApplication(t) => write!(f, "{}", t),
            Self::Subtree(t) if t.is_true() => write!(f, "true"),
            Self::Subtree(t) if t.is_false() => write!(f, "false"),
            Self::Subtree(_) => write!(f, "{{bdd}}"),
            Self::Reference(name) => write!(f, "{{{}}}", name),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum SymbolicBDD {
    False,
    True,
    Var(NamedSymbol),
    Not(Box<Self>),
    Quantifier(QuantifierType, Vec<NamedSymbol>, Box<Self>),
    // quantification over the open atoms matching the given patterns, in which `_` matches any term
    AtomQuantifier(QuantifierType, Vec<DomainConstant>, Box<Self>),
    CountableConst(CountableOperator, Vec<Self>, usize),
    CountableVariable(CountableOperator, Vec<Self>, Vec<Self>),
    // the fixed-point operator with a single transformer variable, initial value (as bool), and the transformer function as a symbolic bdd description
    FixedPoint(NamedSymbol, bool, Box<Self>),
    Ite(Box<Self>, Box<Self>, Box<Self>),
    BinaryOp(BinaryOperator, Box<Self>, Box<Self>),
    Summation(Vec<NamedSymbol>, Box<Self>),
    RuleApplication(DomainConstant),
    Subtree(BDD<NamedSymbol>),
    Reference(String),
}

#[derive(Debug, Clone)]
pub struct ParsedFormula {
    // all variables in the parse tree, sorted according to the variable ordering
    pub vars: Vec<NamedSymbol>,
    // all variables not bound by a quantifier in the parse tree, sorted according to the variable ordering
    pub free_vars: Vec<NamedSymbol>,
    // lookup table, indexed by variable id, for converting a raw variable to a variable in the 'free' set
    pub raw2free: Vec<Option<usize>>,
    // the parse tree
    pub bdd: SymbolicBDD,
    // the environment
    pub env: Rc<BDDEnv<NamedSymbol>>,

    pub definitions: RefCell<FxHashMap<String, ReferenceContents>>,

    // the declared types of symbols, `let f: A;`
    pub signatures: Vec<(NamedSymbol, Signature)>,
}

#[derive(Debug, Clone)]
pub enum ReferenceContents {
    Syntax(SymbolicBDD),
    BDD(BDD<NamedSymbol>),
}

#[derive(Debug, Clone, Copy)]
struct SourcePosition {
    line: usize,
    column: usize,
}

impl Display for SourcePosition {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "line {}, column {}", self.line, self.column)
    }
}

fn too_deep() -> String {
    format!("the formula is nested too deeply (more than {MAX_DEPTH} levels)")
}

/// Operands of an associative operator nested to the left before they are grouped, see [`SymbolicBDD::combine`]
const GROUP_SIZE: usize = 1000;

/// A named definition, and the position of its name
struct Definition {
    name: String,
    position: SourcePosition,
    formula: SymbolicBDD,
}

/// Measures the nesting depth of a formula including the definitions it uses, rejecting cyclic definitions
struct DepthCheck<'a> {
    definitions: FxHashMap<&'a str, &'a Definition>,
    // the depth of a definition, or none while it is being measured
    depths: FxHashMap<&'a str, Option<usize>>,
}

impl<'a> DepthCheck<'a> {
    fn check(definitions: &'a [Definition], formula: &'a SymbolicBDD) -> io::Result<()> {
        let mut check = Self {
            definitions: definitions.iter().map(|d| (d.name.as_str(), d)).collect(),
            depths: FxHashMap::default(),
        };
        for definition in definitions {
            check.definition(&definition.name)?;
        }
        if check.formula(formula)? > MAX_DEPTH {
            return Err(invalid(too_deep()));
        }
        Ok(())
    }

    fn definition(&mut self, name: &'a str) -> io::Result<usize> {
        let Some(&definition) = self.definitions.get(name) else {
            return Ok(0);
        };
        let error = |message| Err(invalid(format!("{message} at {}", definition.position)));

        match self.depths.get(name) {
            Some(Some(depth)) => return Ok(*depth),
            Some(None) => {
                return error(format!("the definition of `{name}` refers to itself"));
            }
            None => {}
        }

        self.depths.insert(name, None);
        let depth = self.formula(&definition.formula)?;
        if depth > MAX_DEPTH {
            return error(too_deep());
        }
        self.depths.insert(name, Some(depth));
        Ok(depth)
    }

    // does not recurse over the formula, as its depth is not known yet
    fn formula(&mut self, formula: &'a SymbolicBDD) -> io::Result<usize> {
        let mut deepest = 0;
        let mut stack = vec![(formula, 1)];
        while let Some((f, mut depth)) = stack.pop() {
            if let SymbolicBDD::Reference(name) = f {
                depth += self.definition(name)?;
            }
            deepest = deepest.max(depth);
            stack.extend(f.children().into_iter().map(|c| (c, depth + 1)));
        }
        Ok(deepest)
    }
}

/// The parser's cursor also remembers where the most recently inspected token came from.
/// Parser errors are created at the point where a token is inspected, so this gives the
/// top-level parser a reliable source location without threading a position through every rule.
struct TokenReader<'a> {
    tokens: &'a [SymbolicBDDToken],
    positions: &'a [SourcePosition],
    index: usize,
    depth: usize,
    last_access_position: Option<SourcePosition>,
}

impl<'a> TokenReader<'a> {
    const fn new(tokens: &'a [SymbolicBDDToken], positions: &'a [SourcePosition]) -> Self {
        Self {
            tokens,
            positions,
            index: 0,
            depth: 0,
            last_access_position: None,
        }
    }

    fn peek(&mut self) -> Option<&'a SymbolicBDDToken> {
        self.last_access_position = self.positions.get(self.index).copied();
        self.tokens.get(self.index)
    }

    fn next(&mut self) -> Option<&'a SymbolicBDDToken> {
        let token = self.peek();
        if token.is_some() {
            self.index += 1;
        }
        token
    }

    /// Parse a nested part of the formula, limiting the recursion depth
    fn nested<T>(&mut self, f: impl FnOnce(&mut Self) -> io::Result<T>) -> io::Result<T> {
        if self.depth == MAX_DEPTH {
            return Err(invalid(too_deep()));
        }
        self.depth += 1;
        let result = f(self);
        self.depth -= 1;
        result
    }

    fn position(&self) -> SourcePosition {
        self.last_access_position
            .or_else(|| self.positions.get(self.index).copied())
            .unwrap_or(SourcePosition { line: 1, column: 1 })
    }
}

impl ParsedFormula {
    /// Check the declarations, and that declared symbols are applied to arguments of their declared types
    fn check_types(&self) -> io::Result<()> {
        crate::types::check(self)
    }

    /// Define a new BDD by name
    pub fn define(&self, name: &str, contents: ReferenceContents) {
        self.definitions
            .borrow_mut()
            .insert(name.to_string(), contents);
    }

    /// Get a reference to a previously defined BDD by name
    pub fn get_definition(&self, name: &str) -> Option<ReferenceContents> {
        self.definitions.borrow().get(name).cloned()
    }

    /// replace a variable in the formula with a new sub-formula
    pub fn replace_var(
        &self,
        formula: &SymbolicBDD,
        var: &NamedSymbol,
        replacement: &SymbolicBDD,
    ) -> SymbolicBDD {
        match formula {
            SymbolicBDD::Var(v) if v == var => replacement.clone(),
            SymbolicBDD::Quantifier(q, v, f) => {
                if v.contains(var) {
                    formula.clone()
                } else {
                    SymbolicBDD::Quantifier(
                        *q,
                        v.clone(),
                        Box::new(self.replace_var(f, var, replacement)),
                    )
                }
            }
            SymbolicBDD::FixedPoint(v, i, f) => {
                if v == var {
                    formula.clone()
                } else {
                    SymbolicBDD::FixedPoint(
                        v.clone(),
                        *i,
                        Box::new(self.replace_var(f, var, replacement)),
                    )
                }
            }
            SymbolicBDD::Ite(a, b, c) => SymbolicBDD::Ite(
                Box::new(self.replace_var(a, var, replacement)),
                Box::new(self.replace_var(b, var, replacement)),
                Box::new(self.replace_var(c, var, replacement)),
            ),
            SymbolicBDD::Not(f) => {
                SymbolicBDD::Not(Box::new(self.replace_var(f, var, replacement)))
            }
            SymbolicBDD::BinaryOp(op, l, r) => SymbolicBDD::BinaryOp(
                *op,
                Box::new(self.replace_var(l, var, replacement)),
                Box::new(self.replace_var(r, var, replacement)),
            ),
            SymbolicBDD::CountableConst(op, n, sz) => SymbolicBDD::CountableConst(
                *op,
                n.iter()
                    .map(|v| self.replace_var(v, var, replacement))
                    .collect(),
                *sz,
            ),
            SymbolicBDD::CountableVariable(op, l, r) => SymbolicBDD::CountableVariable(
                *op,
                l.iter()
                    .map(|v| self.replace_var(v, var, replacement))
                    .collect(),
                r.iter()
                    .map(|v| self.replace_var(v, var, replacement))
                    .collect(),
            ),
            SymbolicBDD::Reference(name) => self.get_definition(name).map_or_else(
                || formula.clone(),
                |t| match t {
                    ReferenceContents::Syntax(_) if !self.var_is_free(formula, var) => {
                        formula.clone()
                    }
                    ReferenceContents::Syntax(syntax) => {
                        self.replace_var(&syntax, var, replacement)
                    }
                    ReferenceContents::BDD(_) => unimplemented!(
                        "variable replacement in referenced BDDs is not supported (yet)"
                    ),
                },
            ),
            SymbolicBDD::True
            | SymbolicBDD::False
            | SymbolicBDD::Subtree(_)
            | SymbolicBDD::Var(_) => formula.clone(),
            SymbolicBDD::Summation(_, _)
            | SymbolicBDD::RuleApplication(_)
            | SymbolicBDD::AtomQuantifier(_, _, _) => {
                unreachable!("removed by the rewriter")
            }
        }
    }

    pub fn to_free_index(&self, ns: &NamedSymbol) -> usize {
        self.raw2free[ns.id].unwrap_or_else(|| panic!("{} is not a free variable", ns))
    }

    pub fn extract_vars(tokens: &[SymbolicBDDToken]) -> Vec<NamedSymbol> {
        tokens
            .iter()
            .filter_map(|t| match t {
                SymbolicBDDToken::Ident(v) => Some(v.clone()),
                _ => None,
            })
            .unique()
            .collect()
    }

    pub fn new(
        contents: &mut dyn BufRead,
        variable_ordering: Option<Vec<NamedSymbol>>,
    ) -> io::Result<Self> {
        Self::new_with_env(Rc::new(BDDEnv::new()), contents, variable_ordering)
    }

    pub fn new_with_env(
        env: Rc<BDDEnv<NamedSymbol>>,
        contents: &mut dyn BufRead,
        variable_ordering: Option<Vec<NamedSymbol>>,
    ) -> io::Result<Self> {
        with_deep_stack(|| Self::ground(env, contents, variable_ordering))
    }

    fn ground(
        env: Rc<BDDEnv<NamedSymbol>>,
        contents: &mut dyn BufRead,
        variable_ordering: Option<Vec<NamedSymbol>>,
    ) -> io::Result<Self> {
        let mut result = Self::parse(env, contents, variable_ordering)?;

        if result.uses_rewriting(&result.bdd) {
            let (bdd, atoms) = Rewriter::rewrite(&result)?;
            // the ground formula is kept in memory while it is evaluated, so it counts towards the memory limit
            let limit = result.env.memory_limit();
            if limit != usize::MAX {
                let bytes = rewriter::nodes(&bdd) * rewriter::FORMULA_NODE_BYTES;
                result.env.set_memory_limit(limit.saturating_sub(bytes));
            }
            result.bdd = bdd;
            result.vars.extend(atoms);
        }

        // ids are not contiguous if a custom ordering contains variables which are not in the formula
        let n = result.vars.iter().map(|v| v.id + 1).max().unwrap_or(0);
        result.raw2free = vec![None; n];
        for v in &result.vars {
            if result.var_is_free(&result.bdd, v) {
                result.raw2free[v.id] = Some(result.free_vars.len());
                result.free_vars.push(v.clone());
            }
        }

        Ok(result)
    }

    /// Parse a formula with its definitions, without applying rewrite rules
    pub fn parse(
        env: Rc<BDDEnv<NamedSymbol>>,
        contents: &mut dyn BufRead,
        variable_ordering: Option<Vec<NamedSymbol>>,
    ) -> io::Result<Self> {
        with_deep_stack(|| Self::parse_tokens(env, contents, variable_ordering))
    }

    fn parse_tokens(
        env: Rc<BDDEnv<NamedSymbol>>,
        contents: &mut dyn BufRead,
        variable_ordering: Option<Vec<NamedSymbol>>,
    ) -> io::Result<Self> {
        let (tokens, positions) =
            SymbolicBDD::tokenize_with_positions(contents, variable_ordering)?;

        let mut vars: Vec<NamedSymbol> = Self::extract_vars(&tokens);
        vars.sort_by_key(|a| a.id);

        let mut token_reader = TokenReader::new(&tokens, &positions);
        let (definitions, signatures, formula) = SymbolicBDD::parse_formula(&mut token_reader)
            .map_err(|error| {
                let position = token_reader.position();
                io::Error::new(error.kind(), format!("{error} at {position}"))
            })?;
        DepthCheck::check(&definitions, &formula)?;

        let result = Self {
            vars,
            free_vars: Vec::new(),
            raw2free: Vec::new(),
            bdd: formula,
            env,
            definitions: Default::default(),
            signatures,
        };

        for definition in definitions {
            result.define(
                &definition.name,
                ReferenceContents::Syntax(definition.formula),
            );
        }
        result.check_types()?;

        Ok(result)
    }

    fn uses_rewriting(&self, formula: &SymbolicBDD) -> bool {
        self.uses_rewriting_memo(&mut FxHashSet::default(), formula)
    }

    fn uses_rewriting_memo(&self, seen: &mut FxHashSet<String>, formula: &SymbolicBDD) -> bool {
        match formula {
            SymbolicBDD::Summation(_, _)
            | SymbolicBDD::RuleApplication(_)
            | SymbolicBDD::AtomQuantifier(_, _, _)
            | SymbolicBDD::Quantifier(QuantifierType::Induction, _, _)
            | SymbolicBDD::BinaryOp(BinaryOperator::Rewrite | BinaryOperator::Equals, _, _) => true,
            SymbolicBDD::Reference(name) => {
                seen.insert(name.clone())
                    && matches!(
                        self.get_definition(name),
                        Some(ReferenceContents::Syntax(definition)) if self.uses_rewriting_memo(seen, &definition)
                    )
            }
            other => other
                .children()
                .into_iter()
                .any(|c| self.uses_rewriting_memo(seen, c)),
        }
    }

    /// Check that every reference used by the formula is defined.
    ///
    /// References may be defined after parsing using [`Self::define`], so this is not checked by the parser.
    /// [`Self::eval`] evaluates an undefined reference to `false`.
    pub fn check_references(&self) -> io::Result<()> {
        with_deep_stack(|| self.check_references_in(&self.bdd, &mut FxHashSet::default()))
    }

    fn check_references_in(
        &self,
        formula: &SymbolicBDD,
        visited: &mut FxHashSet<String>,
    ) -> io::Result<()> {
        if let SymbolicBDD::Reference(name) = formula {
            return match self.get_definition(name) {
                None => Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("undefined reference {{{name}}}"),
                )),
                Some(ReferenceContents::Syntax(definition)) if visited.insert(name.clone()) => {
                    self.check_references_in(&definition, visited)
                }
                Some(_) => Ok(()),
            };
        }

        formula
            .children()
            .into_iter()
            .try_for_each(|f| self.check_references_in(f, visited))
    }

    /// Evaluate the formula.
    ///
    /// # Panics
    ///
    /// Panics if the formula contains a fixed point of a function which is not monotonic, see [`Self::try_eval`].
    pub fn eval(&self) -> BDD<NamedSymbol> {
        self.try_eval().unwrap_or_else(|e| panic!("{e}"))
    }

    /// Evaluate the formula, or return an error if an iteration towards a fixed point is not monotonic.
    pub fn try_eval(&self) -> io::Result<BDD<NamedSymbol>> {
        with_deep_stack(|| self.eval_recursive(&RefCell::default(), &self.bdd))
    }

    // check whether a given variable is bound by a quantifier in the formula
    pub fn var_is_free(&self, formula: &SymbolicBDD, var: &NamedSymbol) -> bool {
        self.var_is_free_memo(&RefCell::default(), formula, var)
    }

    fn var_is_free_memo(
        &self,
        memo: &RefCell<FxHashMap<String, bool>>,
        formula: &SymbolicBDD,
        var: &NamedSymbol,
    ) -> bool {
        match formula {
            SymbolicBDD::Var(v) => v == var,
            SymbolicBDD::Quantifier(_, vars, f) => {
                if !vars.contains(var) {
                    self.var_is_free_memo(memo, f, var)
                } else {
                    false
                }
            }
            SymbolicBDD::Ite(a, b, c) => {
                self.var_is_free_memo(memo, a, var)
                    || self.var_is_free_memo(memo, b, var)
                    || self.var_is_free_memo(memo, c, var)
            }
            SymbolicBDD::Not(f) => self.var_is_free_memo(memo, f, var),
            SymbolicBDD::BinaryOp(_, a, b) => {
                self.var_is_free_memo(memo, a, var) || self.var_is_free_memo(memo, b, var)
            }
            SymbolicBDD::CountableConst(_, sub, _) => {
                sub.iter().any(|f| self.var_is_free_memo(memo, f, var))
            }
            SymbolicBDD::CountableVariable(_, l, r) => {
                l.iter().any(|f| self.var_is_free_memo(memo, f, var))
                    || r.iter().any(|f| self.var_is_free_memo(memo, f, var))
            }
            SymbolicBDD::FixedPoint(v, _, f) => v != var && self.var_is_free_memo(memo, f, var),
            SymbolicBDD::Subtree(_t) => unimplemented!(),
            SymbolicBDD::True | SymbolicBDD::False => false,
            SymbolicBDD::Summation(_, _)
            | SymbolicBDD::RuleApplication(_)
            | SymbolicBDD::AtomQuantifier(_, _, _) => {
                unreachable!("removed by the rewriter")
            }
            SymbolicBDD::Reference(name) => {
                if let Some(&result) = memo.borrow().get(name) {
                    return result;
                }
                let result = match self.get_definition(name) {
                    Some(ReferenceContents::Syntax(syntax)) => {
                        self.var_is_free_memo(memo, &syntax, var)
                    }
                    // a bdd is quantifier free by definition
                    _ => true,
                };
                memo.borrow_mut().insert(name.clone(), result);
                result
            }
        }
    }

    fn eval_all(
        &self,
        memo: &DefinitionMemo,
        formulas: &[SymbolicBDD],
    ) -> io::Result<Vec<BDD<NamedSymbol>>> {
        formulas
            .iter()
            .map(|f| self.eval_recursive(memo, f))
            .collect()
    }

    fn eval_recursive(
        &self,
        memo: &DefinitionMemo,
        root: &SymbolicBDD,
    ) -> io::Result<BDD<NamedSymbol>> {
        Ok(match root {
            SymbolicBDD::False => self.env.mk_const(false),
            SymbolicBDD::True => self.env.mk_const(true),
            SymbolicBDD::Var(v) => self.env.var(v.clone()),
            SymbolicBDD::Not(b) => self.env.not(self.eval_recursive(memo, b)?),
            SymbolicBDD::Quantifier(QuantifierType::Exists, v, b) => {
                self.env.exists(v.clone(), self.eval_recursive(memo, b)?)
            }
            SymbolicBDD::Quantifier(QuantifierType::Forall, v, b) => {
                self.env.all(v.clone(), self.eval_recursive(memo, b)?)
            }
            SymbolicBDD::CountableConst(op, bs, n) => {
                let branches = self.eval_all(memo, bs)?;
                // every number above the number of branches is equivalent, and this one fits in an i64
                let n = (*n).min(branches.len() + 1) as i64;

                match op {
                    CountableOperator::AtMost => self.env.amn(&branches, n),
                    CountableOperator::AtLeast => self.env.aln(&branches, n),
                    CountableOperator::Exactly => self.env.exn(&branches, n),
                    CountableOperator::LessThan => self.env.amn(&branches, n - 1),
                    CountableOperator::MoreThan => self.env.aln(&branches, n + 1),
                }
            }
            SymbolicBDD::CountableVariable(op, l, r) => {
                let l_branches = self.eval_all(memo, l)?;
                let r_branches = self.eval_all(memo, r)?;

                match op {
                    CountableOperator::AtMost => self.env.count_leq(&l_branches, &r_branches),
                    CountableOperator::AtLeast => self.env.count_geq(&l_branches, &r_branches),
                    CountableOperator::Exactly => self.env.count_eq(&l_branches, &r_branches),
                    CountableOperator::LessThan => self.env.count_lt(&l_branches, &r_branches),
                    CountableOperator::MoreThan => self.env.count_gt(&l_branches, &r_branches),
                }
            }
            SymbolicBDD::Ite(c, t, e) => self.env.ite(
                self.eval_recursive(memo, c)?,
                self.eval_recursive(memo, t)?,
                self.eval_recursive(memo, e)?,
            ),
            SymbolicBDD::BinaryOp(op, l, r) => {
                let apply = |l, r| match op {
                    BinaryOperator::And => self.env.and(l, r),
                    BinaryOperator::Or => self.env.or(l, r),
                    BinaryOperator::Xor => self.env.xor(l, r),
                    BinaryOperator::Nor => self.env.nor(l, r),
                    BinaryOperator::Nand => self.env.nand(l, r),
                    BinaryOperator::Implies => self.env.implies(l, r),
                    BinaryOperator::ImpliesInv => self.env.implies(r, l),
                    BinaryOperator::Iff => self.env.as_ref().eq(l, r),
                    other => panic!("unexpected operator: {:?}", other),
                };

                // combine the operands of an associative operator one by one from left to right, so every operand
                // restricts the next, but solve small groups on their own first
                let operands = if op.is_associative() {
                    root.operand_groups(*op)
                } else {
                    vec![l.as_ref(), r.as_ref()]
                };
                let mut operands = operands.into_iter().map(|f| self.eval_recursive(memo, f));
                let first = operands.next().expect("a binary operator has operands")?;
                operands.try_fold(first, |acc, f| io::Result::Ok(apply(acc, f?)))?
            }
            SymbolicBDD::FixedPoint(var, initial, transformer) => {
                self.eval_fixed_point(memo, var, *initial, transformer)?
            }
            SymbolicBDD::Subtree(t) => t.clone(),
            SymbolicBDD::Reference(name) => {
                if let Some(result) = memo.borrow().get(name) {
                    return Ok(result.clone());
                }
                let result = match self.get_definition(name) {
                    Some(ReferenceContents::Syntax(syntax)) => {
                        self.eval_recursive(memo, &syntax)?
                    }
                    Some(ReferenceContents::BDD(bdd)) => bdd,
                    None => self.env.mk_const(false),
                };
                memo.borrow_mut().insert(name.clone(), result.clone());
                result
            }
            SymbolicBDD::Summation(_, _)
            | SymbolicBDD::RuleApplication(_)
            | SymbolicBDD::AtomQuantifier(_, _, _)
            | SymbolicBDD::Quantifier(QuantifierType::Induction, _, _) => {
                unreachable!("removed by the rewriter")
            }
        })
    }

    /// Iterate from `initial` until the result is stable. The iterations of a monotonic function only grow (from
    /// false) or only shrink (from true), so the iteration ends. Any other step is an error, as it may never end.
    fn eval_fixed_point(
        &self,
        memo: &DefinitionMemo,
        var: &NamedSymbol,
        initial: bool,
        transformer: &SymbolicBDD,
    ) -> io::Result<BDD<NamedSymbol>> {
        let mut current = self.env.mk_const(initial);
        loop {
            let next = self.eval_recursive(
                memo,
                &self.replace_var(transformer, var, &SymbolicBDD::Subtree(current.clone())),
            )?;
            if next == current {
                return Ok(current);
            }

            let (smaller, larger) = if initial {
                (&next, &current)
            } else {
                (&current, &next)
            };
            if !self.env.implies(smaller.clone(), larger.clone()).is_true() {
                return Err(invalid(format!(
                    "the fixed point `{} {var}` may not exist, because its formula is not monotonic in `{var}`",
                    if initial { "gfp" } else { "lfp" }
                )));
            }
            current = next;
        }
    }

    pub fn usize2var(&self, usize: usize) -> &NamedSymbol {
        &self.vars[usize]
    }

    pub fn name2var(&self, name: &str) -> Option<NamedSymbol> {
        for v in &self.vars {
            if v.name.as_ref() == name {
                return Some(v.clone());
            }
        }
        None
    }
}

impl SymbolicBDD {
    /// The direct sub-formulas of this formula
    pub fn children(&self) -> Vec<&Self> {
        match self {
            Self::Not(f)
            | Self::Quantifier(_, _, f)
            | Self::AtomQuantifier(_, _, f)
            | Self::FixedPoint(_, _, f)
            | Self::Summation(_, f) => vec![f],
            Self::BinaryOp(_, l, r) => vec![l, r],
            Self::Ite(c, t, e) => vec![c, t, e],
            Self::CountableConst(_, fs, _) => fs.iter().collect(),
            Self::CountableVariable(_, l, r) => l.iter().chain(r).collect(),
            _ => vec![],
        }
    }

    /// The operands of nested applications of `op`, from left to right
    pub fn operands(&self, op: BinaryOperator) -> Vec<&Self> {
        let (mut operands, mut stack) = (Vec::new(), vec![self]);
        while let Some(f) = stack.pop() {
            match f {
                Self::BinaryOp(o, l, r) if *o == op => {
                    stack.push(r);
                    stack.push(l);
                }
                other => operands.push(other),
            }
        }
        operands
    }

    /// The operands of nested applications of `op`, from left to right, in which a nested application with at most
    /// [`MAX_GROUP_OPERANDS`] operands is kept together as a single operand
    fn operand_groups(&self, op: BinaryOperator) -> Vec<&Self> {
        let is_group = |f: &Self| {
            let (mut operands, mut stack) = (0, vec![f]);
            while let Some(f) = stack.pop() {
                match f {
                    Self::BinaryOp(o, l, r) if *o == op => stack.extend([r.as_ref(), l.as_ref()]),
                    _ => operands += 1,
                }
                if operands + stack.len() > MAX_GROUP_OPERANDS {
                    return false;
                }
            }
            true
        };

        let (mut operands, mut stack) = (Vec::new(), vec![self]);
        while let Some(f) = stack.pop() {
            match f {
                // the root is always split, as it is the application being evaluated
                Self::BinaryOp(o, l, r) if *o == op && (std::ptr::eq(f, self) || !is_group(f)) => {
                    stack.extend([r.as_ref(), l.as_ref()]);
                }
                other => operands.push(other),
            }
        }
        operands
    }

    /// Build `l op r`, folding the constants `true` and `false` for `&`, `|` and `=>`
    pub fn binop(op: BinaryOperator, l: Self, r: Self) -> Self {
        use BinaryOperator::{And, Implies, Or};
        use SymbolicBDD::{False, True};

        match (op, l, r) {
            (And, False, _) | (And, _, False) => False,
            (Or, True, _) | (Or, _, True) | (Implies, False, _) | (Implies, _, True) => True,
            (And | Implies, True, r) | (Or, False, r) => r,
            (And, l, True) | (Or, l, False) => l,
            (op, l, r) => Self::BinaryOp(op, Box::new(l), Box::new(r)),
        }
    }

    /// Combine the operands of an associative operator from left to right. Long lists are split in groups, because the
    /// depth of the tree would otherwise be the length of the list.
    pub(crate) fn combine(
        mut operands: Vec<Self>,
        op: impl Fn(Self, Self) -> Self,
    ) -> Option<Self> {
        while operands.len() > GROUP_SIZE {
            let mut rest = operands.into_iter();
            operands = std::iter::from_fn(|| rest.by_ref().take(GROUP_SIZE).reduce(&op)).collect();
        }
        operands.into_iter().reduce(op)
    }

    #[allow(clippy::type_complexity)]
    fn parse_formula(
        tokens: &mut TokenReader,
    ) -> io::Result<(Vec<Definition>, Vec<(NamedSymbol, Signature)>, Self)> {
        let mut definitions = Vec::new();
        let mut signatures = Vec::new();
        let mut defined = FxHashSet::default();

        while eat(SymbolicBDDToken::Let, tokens) {
            if let Some(SymbolicBDDToken::Ident(_)) = tokens.peek() {
                // a declaration `let a, b: A;`
                let mut names = vec![Self::parse_ident(tokens)?];
                while eat(SymbolicBDDToken::Comma, tokens) {
                    names.push(Self::parse_ident(tokens)?);
                }
                expect(SymbolicBDDToken::Colon, tokens)?;
                let signature = Self::parse_signature(tokens)?;
                for name in names {
                    if signatures.iter().any(|(s, _)| *s == name) {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!("{name} is declared twice"),
                        ));
                    }
                    signatures.push((name, signature.clone()));
                }
            } else {
                let name = Self::parse_reference_name(tokens)?;
                let position = tokens.position();
                if !defined.insert(name.clone()) {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("{name} is defined twice"),
                    ));
                }
                expect(SymbolicBDDToken::Assign, tokens)?;
                definitions.push(Definition {
                    name,
                    position,
                    formula: Self::parse_sub_formula(tokens)?,
                });
            }
            expect(SymbolicBDDToken::Semicolon, tokens)?;
        }

        let mut constraints = vec![Self::parse_sub_formula(tokens)?];

        while eat(SymbolicBDDToken::Semicolon, tokens)
            && check(SymbolicBDDToken::Eof, tokens).is_err()
        {
            constraints.push(Self::parse_sub_formula(tokens)?);
        }
        let result = Self::combine(constraints, |l, r| {
            Self::BinaryOp(BinaryOperator::And, Box::new(l), Box::new(r))
        })
        .expect("a formula has at least one constraint");

        expect(SymbolicBDDToken::Eof, tokens)?;

        Ok((definitions, signatures, result))
    }

    /// `A`, `(A1, .., An) -> B` or `pi T1, .., Tk # (A1, .., An) -> B`, where `B` may be `bool`
    fn parse_signature(tokens: &mut TokenReader) -> io::Result<Signature> {
        let mut params = Vec::new();
        if eat(SymbolicBDDToken::Pi, tokens) {
            loop {
                params.push(Self::parse_ident(tokens)?);
                if !eat(SymbolicBDDToken::Comma, tokens) {
                    break;
                }
            }
            expect(SymbolicBDDToken::Hash, tokens)?;
        }
        let mut args = Vec::new();
        if eat(SymbolicBDDToken::OpenParen, tokens) {
            loop {
                args.push(Self::parse_type(tokens)?);
                if !eat(SymbolicBDDToken::Comma, tokens) {
                    break;
                }
            }
            expect(SymbolicBDDToken::CloseParen, tokens)?;
            expect(SymbolicBDDToken::Rewrite, tokens)?;
        }
        let result = if eat(SymbolicBDDToken::Bool, tokens) {
            None
        } else {
            Some(Self::parse_type(tokens)?)
        };
        Ok(Signature {
            params,
            args,
            result,
        })
    }

    /// `type`, a type name, a type variable or a type constructor applied to types, such as `list(T)`
    fn parse_type(tokens: &mut TokenReader) -> io::Result<DomainConstant> {
        if eat(SymbolicBDDToken::Type, tokens) {
            Ok(DomainConstant::Terminal(type_symbol()))
        } else {
            Self::parse_domain_constant(tokens)
        }
    }

    /// The types of the variables bound by a quantifier with this body, from the guards of its `x: A` binders
    pub fn binder_types(q: QuantifierType, body: &Self) -> Vec<(&NamedSymbol, &DomainConstant)> {
        let guard = match (q, body) {
            (QuantifierType::Forall, Self::BinaryOp(BinaryOperator::Implies, guard, _))
            | (QuantifierType::Exists, Self::BinaryOp(BinaryOperator::And, guard, _)) => guard,
            _ => return Vec::new(),
        };
        guard
            .operands(BinaryOperator::And)
            .into_iter()
            .filter_map(|g| match g {
                Self::RuleApplication(atom) => match atom.as_guard() {
                    Some((DomainConstant::Terminal(v), ty)) => Some((v, ty)),
                    _ => None,
                },
                _ => None,
            })
            .collect()
    }

    fn parse_simple_sub_formula(tokens: &mut TokenReader) -> io::Result<Self> {
        match tokens.peek() {
            Some(SymbolicBDDToken::OpenParen) => Self::parse_parentized_formula(tokens),
            Some(SymbolicBDDToken::OpenSquare) => Self::parse_countable_formula(tokens),
            Some(SymbolicBDDToken::False) => {
                expect(SymbolicBDDToken::False, tokens)?;
                Ok(Self::False)
            }
            Some(SymbolicBDDToken::True) => {
                expect(SymbolicBDDToken::True, tokens)?;
                Ok(Self::True)
            }
            Some(SymbolicBDDToken::Reference(_)) => {
                Ok(Self::Reference(Self::parse_reference_name(tokens)?))
            }
            Some(SymbolicBDDToken::Ident(_)) => {
                Ok(Self::from_term(&Self::parse_domain_constant(tokens)?))
            }
            Some(SymbolicBDDToken::Not) => Self::parse_negation(tokens),
            Some(SymbolicBDDToken::Exists) => {
                Self::parse_quantifier(tokens, SymbolicBDDToken::Exists, QuantifierType::Exists)
            }
            Some(SymbolicBDDToken::Forall) => {
                Self::parse_quantifier(tokens, SymbolicBDDToken::Forall, QuantifierType::Forall)
            }
            Some(SymbolicBDDToken::Induct) => {
                Self::parse_quantifier(tokens, SymbolicBDDToken::Induct, QuantifierType::Induction)
            }
            Some(SymbolicBDDToken::GFP) => Self::parse_fixed_point(tokens, true),
            Some(SymbolicBDDToken::LFP) => Self::parse_fixed_point(tokens, false),
            Some(SymbolicBDDToken::If) => Self::parse_ite(tokens),
            Some(SymbolicBDDToken::Sum) => Self::parse_summation(tokens),
            None | Some(SymbolicBDDToken::Eof) => Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "unexpected end of input",
            )),
            Some(other) => Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("unexpected token {other}"),
            )),
        }
    }

    // parse terms in the shape a, a(b), a(b, c(d), ...)
    fn parse_domain_constant(tokens: &mut TokenReader) -> io::Result<DomainConstant> {
        let name = Self::parse_ident(tokens)?;

        if !eat(SymbolicBDDToken::OpenParen, tokens) {
            return Ok(DomainConstant::Terminal(name));
        }

        let mut args = vec![tokens.nested(Self::parse_domain_constant)?];
        while eat(SymbolicBDDToken::Comma, tokens) {
            args.push(tokens.nested(Self::parse_domain_constant)?);
        }
        expect(SymbolicBDDToken::CloseParen, tokens)?;

        Ok(DomainConstant::Application(name, args))
    }

    fn parse_sub_formula(tokens: &mut TokenReader) -> io::Result<Self> {
        tokens.nested(|tokens| Self::parse_binary(tokens, 0))
    }

    // precedence climbing: binary operators with a precedence lower than min_prec end the sub-formula
    fn parse_binary(tokens: &mut TokenReader, min_prec: u8) -> io::Result<Self> {
        let mut left = Self::parse_operand(tokens)?;

        while let Some((op, prec, right_assoc)) = tokens.peek().and_then(binary_operator) {
            if prec < min_prec {
                break;
            }
            let next_prec = if right_assoc { prec } else { prec + 1 };
            let mut operands = vec![left];
            // a chain of an associative operator is combined at once, as it may be long
            loop {
                tokens.next();
                operands.push(tokens.nested(|tokens| Self::parse_binary(tokens, next_prec))?);
                if !op.is_associative()
                    || tokens
                        .peek()
                        .and_then(binary_operator)
                        .is_none_or(|(o, _, _)| o != op)
                {
                    break;
                }
            }
            left = Self::combine(operands, |l, r| {
                Self::BinaryOp(op, Box::new(l), Box::new(r))
            })
            .expect("a binary operator has operands");
        }

        Ok(left)
    }

    fn parse_operand(tokens: &mut TokenReader) -> io::Result<Self> {
        let mut operand = Self::parse_simple_sub_formula(tokens)?;

        while eat(SymbolicBDDToken::OpenSquare, tokens) {
            operand = Self::parse_substitution(tokens, operand)?;
        }

        Ok(operand)
    }

    // f[x := y, ...] is rewritten to: exists x, ... # f & (x <=> y) & ...
    // f[p(_) := q(_), ...] is rewritten to: exists p(_), ... # f & (forall _ # p(_) <=> q(_)) & ...
    fn parse_substitution(tokens: &mut TokenReader, formula: Self) -> io::Result<Self> {
        let mut targets = Vec::new();
        let mut replacements = Vec::new();

        loop {
            targets.push(Self::parse_domain_constant(tokens)?);
            expect(SymbolicBDDToken::Assign, tokens)?;
            replacements.push(if eat(SymbolicBDDToken::True, tokens) {
                Self::True
            } else if eat(SymbolicBDDToken::False, tokens) {
                Self::False
            } else {
                let replacement = Self::parse_domain_constant(tokens)?;
                Self::from_term(&Self::number_wildcards(&replacement, &mut Vec::new()))
            });

            if !eat(SymbolicBDDToken::Comma, tokens) {
                break;
            }
        }

        expect(SymbolicBDDToken::CloseSquare, tokens)?;

        if let Some(v) = replacements.iter().find_map(|r| match r {
            Self::Var(v) if targets.contains(&DomainConstant::Terminal(v.clone())) => Some(v),
            _ => None,
        }) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "Substitution target {} cannot also be used as a replacement",
                    v
                ),
            ));
        }

        let mut body = formula;
        for (target, replacement) in targets.iter().zip(replacements) {
            let mut wildcards = Vec::new();
            let mut binding = Self::BinaryOp(
                BinaryOperator::Iff,
                Box::new(Self::from_term(&Self::number_wildcards(
                    target,
                    &mut wildcards,
                ))),
                Box::new(replacement),
            );
            if !wildcards.is_empty() {
                binding = Self::Quantifier(QuantifierType::Forall, wildcards, Box::new(binding));
            }
            body = Self::BinaryOp(BinaryOperator::And, Box::new(body), Box::new(binding));
        }

        let targets = targets.into_iter().map(|t| (t, None)).collect();
        Self::quantify(QuantifierType::Exists, targets, body)
    }

    /// Replace the n-th `_` in a term by the n-th wildcard variable, shared by the target and replacement of a substitution
    fn number_wildcards(t: &DomainConstant, wildcards: &mut Vec<NamedSymbol>) -> DomainConstant {
        match t {
            DomainConstant::Terminal(v) if v.name.as_str() == "_" => {
                let w = NamedSymbol {
                    name: v.name.clone(),
                    id: usize::MAX / 4 + wildcards.len(),
                };
                wildcards.push(w.clone());
                DomainConstant::Terminal(w)
            }
            DomainConstant::Terminal(_) => t.clone(),
            DomainConstant::Application(f, args) => DomainConstant::Application(
                f.clone(),
                args.iter()
                    .map(|a| Self::number_wildcards(a, wildcards))
                    .collect(),
            ),
        }
    }

    pub(crate) fn from_term(t: &DomainConstant) -> Self {
        match t {
            DomainConstant::Terminal(name) => Self::Var(name.clone()),
            application => Self::RuleApplication(application.clone()),
        }
    }

    fn parse_ite(tokens: &mut TokenReader) -> io::Result<Self> {
        expect(SymbolicBDDToken::If, tokens)?;
        let cond = Self::parse_sub_formula(tokens)?;
        expect(SymbolicBDDToken::Then, tokens)?;
        let then = Self::parse_sub_formula(tokens)?;
        expect(SymbolicBDDToken::Else, tokens)?;
        let else_ = Self::parse_sub_formula(tokens)?;

        Ok(Self::Ite(Box::new(cond), Box::new(then), Box::new(else_)))
    }

    fn parse_formula_list(tokens: &mut TokenReader) -> io::Result<Vec<Self>> {
        expect(SymbolicBDDToken::OpenSquare, tokens)?;
        let mut subforms = Vec::new();

        loop {
            if check(SymbolicBDDToken::CloseSquare, tokens).is_err() {
                subforms.push(Self::parse_sub_formula(tokens)?);

                // if no comma is found after the sub-formula, the formula should end with a closing square bracket
                if check(SymbolicBDDToken::Comma, tokens).is_err() {
                    break;
                } else {
                    // otherwise expect a comma
                    expect(SymbolicBDDToken::Comma, tokens)?;
                }
            } else {
                break;
            }
        }

        expect(SymbolicBDDToken::CloseSquare, tokens)?;

        Ok(subforms)
    }

    fn parse_countable(tokens: &mut TokenReader) -> io::Result<usize> {
        match tokens.next() {
            Some(SymbolicBDDToken::Countable(n)) => Ok(*n),
            other => Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("expected a number, found {}", found_token(other)),
            )),
        }
    }

    fn parse_countable_formula(tokens: &mut TokenReader) -> io::Result<Self> {
        let leftlist = Self::parse_formula_list(tokens)?;

        let operator = match tokens.next() {
            Some(SymbolicBDDToken::Eq) => CountableOperator::Exactly,
            Some(SymbolicBDDToken::ImpliesInv) => CountableOperator::AtMost,
            Some(SymbolicBDDToken::Geq) => CountableOperator::AtLeast,
            Some(SymbolicBDDToken::Lt) => CountableOperator::LessThan,
            Some(SymbolicBDDToken::Gt) => CountableOperator::MoreThan,
            other => {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "expected a comparison operator, found {}",
                        found_token(other)
                    ),
                ));
            }
        };

        if check(SymbolicBDDToken::OpenSquare, tokens).is_ok() {
            let rightlist = Self::parse_formula_list(tokens)?;

            Ok(Self::CountableVariable(operator, leftlist, rightlist))
        } else {
            let count = Self::parse_countable(tokens)?;

            Ok(Self::CountableConst(operator, leftlist, count))
        }
    }

    fn parse_ident(tokens: &mut TokenReader) -> io::Result<NamedSymbol> {
        match tokens.next() {
            Some(SymbolicBDDToken::Ident(var)) => Ok(var.clone()),
            other => Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("expected an identifier, found {}", found_token(other)),
            )),
        }
    }

    fn parse_reference_name(tokens: &mut TokenReader) -> io::Result<String> {
        match tokens.next() {
            Some(SymbolicBDDToken::Reference(name)) => Ok(name.clone()),
            other => Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("expected a reference, found {}", found_token(other)),
            )),
        }
    }

    // parse the binders of a quantifier or summation up to the closing hash: variables, typed variables `x: A`
    // or atom patterns
    fn parse_binder_list(
        tokens: &mut TokenReader,
    ) -> io::Result<Vec<(DomainConstant, Option<DomainConstant>)>> {
        let mut binders = Vec::new();
        while check(SymbolicBDDToken::Hash, tokens).is_err() {
            let binder = Self::parse_domain_constant(tokens)?;
            let ty = if eat(SymbolicBDDToken::Colon, tokens) {
                Some(Self::parse_type(tokens)?)
            } else {
                None
            };
            binders.push((binder, ty));
            if !eat(SymbolicBDDToken::Comma, tokens) {
                break;
            }
        }
        expect(SymbolicBDDToken::Hash, tokens)?;
        Ok(binders)
    }

    fn parse_fixed_point(tokens: &mut TokenReader, initial: bool) -> io::Result<Self> {
        expect(
            if initial {
                SymbolicBDDToken::GFP
            } else {
                SymbolicBDDToken::LFP
            },
            tokens,
        )?;

        let transformer_var = Self::parse_ident(tokens)?;

        expect(SymbolicBDDToken::Hash, tokens)?;

        let formula = Self::parse_sub_formula(tokens)?;

        Ok(Self::FixedPoint(
            transformer_var,
            initial,
            Box::new(formula),
        ))
    }

    fn parse_quantifier(
        tokens: &mut TokenReader,
        token: SymbolicBDDToken,
        q: QuantifierType,
    ) -> io::Result<Self> {
        expect(token, tokens)?;
        let binders = Self::parse_binder_list(tokens)?;
        let formula = Self::parse_sub_formula(tokens)?;
        Self::quantify(q, binders, formula)
    }

    fn quantify(
        q: QuantifierType,
        binders: Vec<(DomainConstant, Option<DomainConstant>)>,
        mut formula: Self,
    ) -> io::Result<Self> {
        let mut vars = Vec::new();
        let mut atoms = Vec::new();
        let mut guards = Vec::new();
        for (binder, ty) in binders {
            match (binder, ty) {
                (DomainConstant::Terminal(v), ty) => {
                    if let Some(ty) = ty {
                        guards.push(Self::RuleApplication(DomainConstant::has_type(
                            DomainConstant::Terminal(v.clone()),
                            ty,
                        )));
                    }
                    vars.push(v);
                }
                (atom, None) => atoms.push(atom),
                (atom, Some(_)) => {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        format!("the atom pattern {atom} cannot have a type"),
                    ));
                }
            }
        }

        if !atoms.is_empty() {
            if q == QuantifierType::Induction {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "an induction cannot range over atoms",
                ));
            }
            formula = Self::AtomQuantifier(q, atoms, Box::new(formula));
            if vars.is_empty() {
                return Ok(formula);
            }
        }

        if let Some(guard) = guards
            .into_iter()
            .reduce(|l, r| Self::BinaryOp(BinaryOperator::And, Box::new(l), Box::new(r)))
        {
            // `forall x: A # f` is `forall x # x: A => f`, and `exists x: A # f` is `exists x # x: A & f`
            let op = match q {
                QuantifierType::Forall => BinaryOperator::Implies,
                QuantifierType::Exists => BinaryOperator::And,
                QuantifierType::Induction => {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "the variables of an induction cannot have a type",
                    ));
                }
            };
            formula = Self::BinaryOp(op, Box::new(guard), Box::new(formula));
        }

        Ok(Self::Quantifier(q, vars, Box::new(formula)))
    }

    fn parse_summation(tokens: &mut TokenReader) -> io::Result<Self> {
        expect(SymbolicBDDToken::Sum, tokens)?;
        let vars = Self::parse_binder_list(tokens)?
            .into_iter()
            .map(|binder| match binder {
                (DomainConstant::Terminal(v), None) => Ok(v),
                (atom, _) => Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("Expected variable in summation, got {atom}"),
                )),
            })
            .collect::<io::Result<_>>()?;

        let formula = Self::parse_sub_formula(tokens)?;

        Ok(Self::Summation(vars, Box::new(formula)))
    }

    fn parse_negation(tokens: &mut TokenReader) -> io::Result<Self> {
        expect(SymbolicBDDToken::Not, tokens)?;

        let operand = tokens.nested(Self::parse_simple_sub_formula)?;
        Ok(Self::Not(Box::new(operand)))
    }

    fn parse_parentized_formula(tokens: &mut TokenReader) -> io::Result<Self> {
        expect(SymbolicBDDToken::OpenParen, tokens)?;
        let subform = Self::parse_sub_formula(tokens)?;
        expect(SymbolicBDDToken::CloseParen, tokens)?;

        Ok(subform)
    }

    pub fn tokenize(
        contents: &mut dyn BufRead,
        variable_ordering: Option<Vec<NamedSymbol>>,
    ) -> io::Result<Vec<SymbolicBDDToken>> {
        Self::tokenize_with_positions(contents, variable_ordering).map(|(tokens, _)| tokens)
    }

    fn tokenize_with_positions(
        contents: &mut dyn BufRead,
        variable_ordering: Option<Vec<NamedSymbol>>,
    ) -> io::Result<(Vec<SymbolicBDDToken>, Vec<SourcePosition>)> {
        let mut src: String = String::new();
        let mut result = Vec::new();
        let mut positions = Vec::new();
        let mut source_cursor = 0;
        let mut line = 1;
        let mut column = 1;

        let mut variable_indexes: FxHashMap<String, usize> = FxHashMap::default();
        let mut definitions: FxHashSet<String> = FxHashSet::default();
        let mut var_id_counter: usize = 0;

        if let Some(variables) = variable_ordering {
            for var in variables {
                variable_indexes.insert(var.name.as_ref().clone(), var.id);
                if var.id >= var_id_counter {
                    var_id_counter = var.id + 1;
                }
            }
        }

        contents.read_to_string(&mut src)?;
        // the input may be NUL-terminated
        let src = src.trim_end_matches('\0');

        for c in TOKENIZER.captures_iter(src) {
            let capture = c.get_match();
            let skipped = &src[source_cursor..capture.start()];
            check_skipped(skipped, line, column)?;
            advance_source_location(skipped, &mut line, &mut column);
            let token_position = SourcePosition { line, column };

            if let Some(symbol) = c.name("symbol") {
                match symbol.as_str() {
                    "&" | "*" => result.push(SymbolicBDDToken::And),
                    "|" | "+" => result.push(SymbolicBDDToken::Or),
                    "^" => result.push(SymbolicBDDToken::Xor),
                    "-" | "!" => result.push(SymbolicBDDToken::Not),
                    "=>" => result.push(SymbolicBDDToken::Implies),
                    "->" => result.push(SymbolicBDDToken::Rewrite),
                    "<=" => result.push(SymbolicBDDToken::ImpliesInv),
                    "<=>" => result.push(SymbolicBDDToken::Iff),
                    "#" => result.push(SymbolicBDDToken::Hash),
                    "=" => result.push(SymbolicBDDToken::Eq),
                    "<" => result.push(SymbolicBDDToken::Lt),
                    ">" => result.push(SymbolicBDDToken::Gt),
                    ">=" => result.push(SymbolicBDDToken::Geq),
                    "(" => result.push(SymbolicBDDToken::OpenParen),
                    ")" => result.push(SymbolicBDDToken::CloseParen),
                    "[" => result.push(SymbolicBDDToken::OpenSquare),
                    "]" => result.push(SymbolicBDDToken::CloseSquare),
                    ":=" => {
                        // earlier uses of the name were read as a variable
                        if let [
                            tokens @ ..,
                            SymbolicBDDToken::Let,
                            SymbolicBDDToken::Reference(name),
                        ] = result.as_slice()
                            && variable_indexes.contains_key(name)
                            && tokens.iter().any(
                                |t| matches!(t, SymbolicBDDToken::Ident(v) if v.name.as_ref() == name),
                            )
                        {
                            return Err(io::Error::new(
                                io::ErrorKind::InvalidData,
                                format!(
                                    "{name} is used before its definition at line {line}, column {column}"
                                ),
                            ));
                        }
                        result.push(SymbolicBDDToken::Assign);
                    }
                    ":" | "," => {
                        // `let a, b: A;` declares `a` and `b`, so `a` is not the name of a definition
                        if let [.., SymbolicBDDToken::Let, SymbolicBDDToken::Reference(name)] =
                            result.as_slice()
                        {
                            let name = name.clone();
                            definitions.remove(&name);
                            result.pop();
                            let name_position = positions
                                .pop()
                                .expect("a reference token has a source position");
                            result.push(SymbolicBDDToken::Ident(ident(
                                &name,
                                &mut variable_indexes,
                                &mut var_id_counter,
                            )));
                            positions.push(name_position);
                        }
                        result.push(if symbol.as_str() == ":" {
                            SymbolicBDDToken::Colon
                        } else {
                            SymbolicBDDToken::Comma
                        });
                    }
                    ";" => result.push(SymbolicBDDToken::Semicolon),
                    _ => {
                        return Err(io::Error::new(
                            io::ErrorKind::InvalidData,
                            format!(
                                "unknown symbol `{}` at line {}, column {}",
                                symbol.as_str(),
                                token_position.line,
                                token_position.column
                            ),
                        ));
                    }
                }
            } else if let Some(reference) = c.name("reference") {
                result.push(SymbolicBDDToken::Reference(reference.as_str().to_string()));
            } else if let Some(identifier) = c.name("identifier") {
                match identifier.as_str() {
                    "false" => result.push(SymbolicBDDToken::False),
                    "true" => result.push(SymbolicBDDToken::True),
                    "not" => result.push(SymbolicBDDToken::Not),
                    "and" => result.push(SymbolicBDDToken::And),
                    "or" => result.push(SymbolicBDDToken::Or),
                    "xor" => result.push(SymbolicBDDToken::Xor),
                    "nor" => result.push(SymbolicBDDToken::Nor),
                    "nand" => result.push(SymbolicBDDToken::Nand),
                    "implies" | "in" => result.push(SymbolicBDDToken::Implies),
                    "iff" | "eq" => result.push(SymbolicBDDToken::Iff),
                    "exists" | "any" => result.push(SymbolicBDDToken::Exists),
                    "forall" | "all" => result.push(SymbolicBDDToken::Forall),
                    "induct" => result.push(SymbolicBDDToken::Induct),
                    "if" => result.push(SymbolicBDDToken::If),
                    "then" => result.push(SymbolicBDDToken::Then),
                    "else" => result.push(SymbolicBDDToken::Else),
                    "sum" => result.push(SymbolicBDDToken::Sum),
                    "gfp" | "nu" => result.push(SymbolicBDDToken::GFP),
                    "lfp" | "mu" => result.push(SymbolicBDDToken::LFP),
                    "let" => result.push(SymbolicBDDToken::Let),
                    "type" => result.push(SymbolicBDDToken::Type),
                    "bool" => result.push(SymbolicBDDToken::Bool),
                    "pi" => result.push(SymbolicBDDToken::Pi),
                    name if result.last() == Some(&SymbolicBDDToken::Let)
                        || definitions.contains(name) =>
                    {
                        if result.last() == Some(&SymbolicBDDToken::Let) {
                            definitions.insert(name.to_string());
                        }
                        result.push(SymbolicBDDToken::Reference(name.to_string()));
                    }
                    var => result.push(SymbolicBDDToken::Ident(ident(
                        var,
                        &mut variable_indexes,
                        &mut var_id_counter,
                    ))),
                }
            } else if let Some(number) = c.name("countable") {
                let parsed_number = number.as_str().parse().map_err(|_| {
                    invalid(format!(
                        "`{}` is not a number up to {} at {token_position}",
                        number.as_str(),
                        usize::MAX
                    ))
                })?;
                result.push(SymbolicBDDToken::Countable(parsed_number));
            } else if c.name("eof").is_some() {
                result.push(SymbolicBDDToken::Eof);
            } else if c.name("comment").is_some() {
                // ignore comments
            } else {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!(
                        "unknown token at line {}, column {}",
                        token_position.line, token_position.column
                    ),
                ));
            }

            while positions.len() < result.len() {
                positions.push(token_position);
            }
            advance_source_location(&src[capture.start()..capture.end()], &mut line, &mut column);
            source_cursor = capture.end();
        }

        check_skipped(&src[source_cursor..], line, column)?;

        // force-insert EOF if not exists
        if result.last() != Some(&SymbolicBDDToken::Eof) {
            result.push(SymbolicBDDToken::Eof);
            positions.push(SourcePosition { line, column });
        }

        Ok((result, positions))
    }
}

fn advance_source_location(fragment: &str, line: &mut usize, column: &mut usize) {
    for character in fragment.chars() {
        if character == '\n' {
            *line += 1;
            *column = 1;
        } else {
            *column += 1;
        }
    }
}

/// The symbol of an identifier: the same name always has the same id
fn ident(name: &str, indexes: &mut FxHashMap<String, usize>, counter: &mut usize) -> NamedSymbol {
    let id = *indexes.entry(name.to_string()).or_insert_with(|| {
        *counter += 1;
        *counter - 1
    });
    NamedSymbol {
        name: Rc::new(name.to_string()),
        id,
    }
}

// precedence and right-associativity of a binary operator token
const fn binary_operator(token: &SymbolicBDDToken) -> Option<(BinaryOperator, u8, bool)> {
    match token {
        SymbolicBDDToken::Iff => Some((BinaryOperator::Iff, 1, false)),
        SymbolicBDDToken::Implies => Some((BinaryOperator::Implies, 2, true)),
        SymbolicBDDToken::Rewrite => Some((BinaryOperator::Rewrite, 2, true)),
        SymbolicBDDToken::ImpliesInv => Some((BinaryOperator::ImpliesInv, 2, false)),
        SymbolicBDDToken::Or => Some((BinaryOperator::Or, 3, false)),
        SymbolicBDDToken::Nor => Some((BinaryOperator::Nor, 3, false)),
        SymbolicBDDToken::Xor => Some((BinaryOperator::Xor, 4, false)),
        SymbolicBDDToken::And => Some((BinaryOperator::And, 5, false)),
        SymbolicBDDToken::Nand => Some((BinaryOperator::Nand, 5, false)),
        SymbolicBDDToken::Eq => Some((BinaryOperator::Equals, 6, false)),
        _ => None,
    }
}

// only whitespace may be skipped between tokens
fn check_skipped(skipped: &str, mut line: usize, mut column: usize) -> io::Result<()> {
    let Some((i, c)) = skipped.char_indices().find(|(_, c)| !c.is_whitespace()) else {
        return Ok(());
    };
    advance_source_location(&skipped[..i], &mut line, &mut column);
    Err(io::Error::new(
        io::ErrorKind::InvalidData,
        format!("unexpected character {c:?} at line {line}, column {column}"),
    ))
}

fn expect(token: SymbolicBDDToken, tokens: &mut TokenReader) -> io::Result<()> {
    match tokens.next() {
        Some(found) if found == &token => Ok(()),
        found => Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("expected {token}, found {}", found_token(found)),
        )),
    }
}

fn eat(token: SymbolicBDDToken, tokens: &mut TokenReader) -> bool {
    if tokens.peek().is_some_and(|found| *found == token) {
        tokens.next();
        true
    } else {
        false
    }
}

fn check(token: SymbolicBDDToken, tokens: &mut TokenReader) -> io::Result<()> {
    match tokens.peek() {
        Some(found) if *found == token => Ok(()),
        found => Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("expected {token}, found {}", found_token(found)),
        )),
    }
}

fn found_token(token: Option<&SymbolicBDDToken>) -> String {
    match token {
        None | Some(SymbolicBDDToken::Eof) => "end of input".to_string(),
        Some(token) => token.to_string(),
    }
}
