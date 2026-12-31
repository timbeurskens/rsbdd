//! Sets of numbers, stored as BDDs over their bits.
//!
//! A large set with a regular structure needs few nodes, which makes a [`BDDSet`] suitable for exploring state spaces:
//! see `examples/lights_out.rs`. Variable `i` of the BDD is true for the numbers in which bit `i` is 0.

use std::cell::RefCell;
use std::rc::Rc;

use crate::bdd::*;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BDDSet {
    env: Rc<BDDEnv<usize>>,
    pub bdd: RefCell<BDD<usize>>,
    bits: usize,
}

pub trait BDDCategorizable {
    fn categorize(&self, c: usize) -> bool;
}

impl BDDCategorizable for usize {
    fn categorize(&self, c: usize) -> bool {
        (self >> c) & 1 == 0
    }
}

impl BDDSet {
    pub fn new(bits: usize) -> Self {
        let env = BDDEnv::new();
        Self::with_env(bits, &Rc::new(env))
    }

    pub fn with_env(bits: usize, env: &Rc<BDDEnv<usize>>) -> Self {
        Self {
            env: env.clone(),
            bdd: RefCell::new(env.mk_const(false)),
            bits,
        }
    }

    pub fn from_bdd(bdd: &BDD<usize>, bits: usize, env: &Rc<BDDEnv<usize>>) -> Self {
        Self {
            env: env.clone(),
            bdd: RefCell::new(bdd.clone()),
            bits,
        }
    }

    pub fn empty(&self) -> &Self {
        self.bdd.replace(self.env.mk_const(false));
        self
    }

    pub fn universe(&self) -> &Self {
        self.bdd.replace(self.env.mk_const(true));
        self
    }

    pub fn from_element<T: BDDCategorizable>(e: T, bits: usize, env: &Rc<BDDEnv<usize>>) -> Self {
        let new_set = Self::with_env(bits, env);
        new_set.insert(e);

        new_set
    }

    pub fn insert<T: BDDCategorizable>(&self, e: T) -> &Self {
        let new_item = (0..self.bits)
            .map(|i| {
                if e.categorize(i) {
                    self.env.var(i)
                } else {
                    self.env.not(self.env.var(i))
                }
            })
            .fold(self.env.mk_const(true), |a, e| self.env.and(a, e));

        let _self = self.bdd.borrow().clone();

        self.bdd.replace(self.env.or(_self, new_item));
        self
    }

    /// Add all elements of `other` to this set
    pub fn union(&self, other: &Self) -> &Self {
        let result = self.env.or(self.to_bdd(), other.to_bdd());
        self.bdd.replace(result);
        self
    }

    /// Keep only the elements that are also in `other`
    pub fn intersect(&self, other: &Self) -> &Self {
        let result = self.env.and(self.to_bdd(), other.to_bdd());
        self.bdd.replace(result);
        self
    }

    /// Remove all elements of `other` from this set (the relative complement `self \ other`)
    pub fn complement(&self, other: &Self) -> &Self {
        let result = self.env.and(self.to_bdd(), self.env.not(other.to_bdd()));
        self.bdd.replace(result);
        self
    }

    /// Determine whether `e` is in this set, without changing the set
    pub fn contains<T: BDDCategorizable>(&self, e: T) -> bool {
        let singleton = Self::from_element(e, self.bits, &self.env).to_bdd();
        self.env.and(self.to_bdd(), singleton.clone()) == singleton
    }

    // Clones the BDD so that no borrow is held while the set is updated, as `other` may be `self`.
    fn to_bdd(&self) -> BDD<usize> {
        self.bdd.borrow().clone()
    }
}
