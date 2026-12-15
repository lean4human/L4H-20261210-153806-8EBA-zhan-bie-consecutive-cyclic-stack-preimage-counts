-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S1.Words.Patterns.CyclicStackPreimages

open D5.S1.Words.Patterns.CyclicStackPreimages (cyclicStackSort drain fibre forbidden process target)

private theorem zhanBieDrain_eq (x : ℕ) (stack : List ℕ) :
    zhanBieDrain x stack = drain x stack := by
  induction stack with
  | nil => rfl
  | cons a stack ih =>
      cases stack with
      | nil => rfl
      | cons b stack =>
          simp only [zhanBieDrain, drain, zhanBieForbidden, forbidden, ih]

private theorem zhanBieProcess_eq (input stack : List ℕ) :
    zhanBieProcess input stack = process input stack := by
  induction input generalizing stack with
  | nil => rfl
  | cons x input ih =>
      simp only [zhanBieProcess, process, zhanBieDrain_eq, ih]

private theorem zhanBieFibre_eq (n : ℕ) : zhanBieFibre n = fibre n := by
  have sameSort (input : List ℕ) : zhanBieCyclicStackSort input = cyclicStackSort input :=
    zhanBieProcess_eq input []
  have sameOutput : zhanBieOutput n = target n := rfl
  have samePredicate :
      (fun input => decide (zhanBieCyclicStackSort input = zhanBieOutput n)) =
        (fun input => decide (cyclicStackSort input = target n)) := by
    funext input
    exact congrArg₂ (fun output expected : List ℕ => decide (output = expected))
      (sameSort input) sameOutput
  exact congrArg (fun keep => (List.range' 1 n).permutations.filter keep) samePredicate

theorem wishpool_solution : wishpool_target_prop := by
  intro m hm
  simp only [zhanBieFibre_eq]
  exact D5.S1.Words.Patterns.CyclicStackPreimages.zhan_bie_conjectures_3_4 m hm
