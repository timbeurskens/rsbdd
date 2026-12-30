use std::rc::Rc;

use pretty_assertions::assert_eq;

use rsbdd::bdd::BDDEnv;
use rsbdd::set::BDDSet;

const BITS: usize = 4;

fn set(env: &Rc<BDDEnv<usize>>, elements: &[usize]) -> BDDSet {
    let result = BDDSet::with_env(BITS, env);
    for &e in elements {
        result.insert(e);
    }
    result
}

fn elements(set: &BDDSet) -> Vec<usize> {
    (0..1 << BITS).filter(|&e| set.contains(e)).collect()
}

#[test]
fn test_set_contains_does_not_change_the_set() {
    let env = Rc::new(BDDEnv::new());
    let s = set(&env, &[2, 5]);

    assert!(s.contains(2));
    assert!(s.contains(5));
    assert!(!s.contains(3));
    assert!(s.contains(2));
    assert_eq!(s, set(&env, &[5, 2]));
    assert_eq!(elements(&s), vec![2, 5]);
}

#[test]
fn test_set_operations() {
    let env = Rc::new(BDDEnv::new());
    let other = set(&env, &[2, 3, 9]);

    assert_eq!(elements(set(&env, &[2, 5]).union(&other)), vec![2, 3, 5, 9]);
    assert_eq!(elements(set(&env, &[2, 5]).intersect(&other)), vec![2]);
    assert_eq!(elements(set(&env, &[2, 5]).complement(&other)), vec![5]);
    assert_eq!(elements(&other), vec![2, 3, 9]);
}

#[test]
fn test_set_empty_and_universe() {
    let env = Rc::new(BDDEnv::new());
    let empty = set(&env, &[]);
    let universe = set(&env, &[]);
    universe.universe();

    assert_eq!(elements(&empty), Vec::<usize>::new());
    assert_eq!(elements(&universe), (0..1 << BITS).collect::<Vec<_>>());

    assert_eq!(empty.clone().complement(&universe), &empty);
    assert_eq!(universe.clone().complement(&empty), &universe);
    assert_eq!(universe.clone().complement(&universe), &empty);
}

#[test]
fn test_set_combined_with_itself() {
    let env = Rc::new(BDDEnv::new());
    let s = set(&env, &[2, 5]);

    assert_eq!(elements(s.union(&s)), vec![2, 5]);
    assert_eq!(elements(s.intersect(&s)), vec![2, 5]);
    assert_eq!(elements(s.complement(&s)), Vec::<usize>::new());
}

#[test]
#[should_panic(expected = "different environment")]
fn test_set_rejects_other_environment() {
    BDDSet::from_element(2, BITS, &Rc::new(BDDEnv::new())).union(&BDDSet::new(BITS));
}
