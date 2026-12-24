module
public import DCH.Unified.Merger.PhysMergerFinal.BackPrep.Source
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackPrep
open PointerMachine HeapFrame MergerBands
open FingerTree24Mut (Step)
open scoped Classical

theorem rightReg {m n : ℕ} (a : Fin m → Word) (b : Fin n → Word) (h : Rows 10) (i : Fin n) :
    (Banks.store a b h).reg (Fin.natAdd m i) = b i := Banks.right_reg a b h i

@[simp] theorem gatherRight {m n : ℕ} (a : Fin m → Word) (s : Store n 10) :
    RegisterMap.gather (Banks.right m n) (Banks.store a s.reg s.heap) = s := by
  cases s
  simp [RegisterMap.gather,Function.comp_def]
  rfl

section
variable {m n : ℕ} (nil : Fin m) (route : Fin n → Option (Source m))

def routeStep (i : Fin n) : Step (m+n) 10 :=
  match route i with
  | none => .skip
  | some e => e.instruction nil i

def routeList : List (Fin n) := (List.finRange n).filter fun i => (route i).isSome

def routeRoutine : Routine (m+n) 10 :=
  (Step.seqList ((routeList route).map (routeStep nil route))).toRoutine (Fin.castAdd n nil)

def routed (r : Fin m → Word) (d : Fin n → Word) (i : Fin n) : Word :=
  ((route i).map (Source.value r)).getD (d i)

private theorem route_exec (r : Fin m → Word) (d : Fin n → Word) (h : Rows 10)
    (hn : r nil = .nil) (xs : List (Fin n)) :
    (Step.seqList (xs.map (routeStep nil route))).exec (Banks.store r d h) =
      some (Banks.store r (fun i => if i ∈ xs then routed route r d i else d i) h) := by
  have single (x : Fin n) (b : Fin n → Word) :
      (routeStep nil route x).exec (Banks.store r b h) =
        some (Banks.store r (Function.update b x (routed route r b x)) h) := by
    cases eq : route x with
    | none => simp [routeStep,eq,Step.exec,routed,Function.update_eq_self]
    | some e => simpa [routeStep,eq,routed] using e.exec r b hn x h
  induction xs generalizing d with
  | nil => simp [Step.seqList,Step.exec]
  | cons x xs ih =>
    cases xs with
    | nil =>
      rw [List.map_cons,List.map_nil,Step.seqList,single]
      congr 2
      funext i
      by_cases eq : i = x <;> simp [eq]
    | cons y ys =>
      change ((Step.seq (routeStep nil route x)
        (Step.seqList ((y::ys).map (routeStep nil route)))).exec _) = _
      rw [Step.exec,single,Option.bind_some,ih]
      congr 2
      funext i
      by_cases eq : i = x
      · subst i; by_cases hm : x ∈ y::ys <;> cases he : route x <;>
          simp [hm,he,routed]
      · simp [eq,Function.update_of_ne,routed]

private theorem route_allocs (xs : List (Fin n)) :
    (Step.seqList (xs.map (routeStep nil route))).allocs = 0 := by
  have single (i : Fin n) : (routeStep nil route i).allocs = 0 := by
    cases eq : route i <;> simp [routeStep,eq,Step.allocs]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => simp [Step.seqList, single]
    | cons y ys => simpa [Step.seqList, Step.allocs, single] using ih

def routeCost := (Step.seqList ((routeList route).map (routeStep nil route))).cost

theorem route_runs (r : Fin m → Word) (d : Fin n → Word) (h : Rows 10) (hn : r nil = .nil) :
    (routeRoutine nil route).Runs (Banks.store r d h) (Banks.store r (routed route r d) h)
      (routeCost nil route) h.keys.card := by
  have go := route_exec nil route r d h hn (routeList route)
  have spec : (fun i => if i ∈ routeList route then routed route r d i else d i) = routed route r d := by
    funext i
    cases eq : route i <;> simp [routeList,eq,routed]
  rw [spec] at go
  change (routeRoutine nil route).Runs _ _ _ (Banks.store r d h).size
  simpa only [routeRoutine,routeCost,route_allocs,Nat.add_zero] using
    (Step.sound _ (Fin.castAdd n nil) go).1

end
end DCH.Unified.Merger.PhysMergerFinal.BackPrep
