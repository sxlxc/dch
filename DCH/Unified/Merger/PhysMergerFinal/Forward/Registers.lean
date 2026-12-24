module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Probe
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Mark
import Mathlib.Tactic

/-! A separate register bank saves the interval fingers and pending
sibling stack while the contact routines use all three scan banks. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Forward
open TwoPhaseEngine TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}


variable {a b : Loc} {east : Bool}

open FingerTree24Mut (Item Tree24Model)
variable {vs : List Loc} {xs : List Item} {o : Heap} {d : Span}

open Contact (Bank)
open GuardWindowBridge Schedule

abbrev N := (R_tp+R_tp)+R_tp
abbrev Width := N + 9
abbrev Mem := Store Width 10
abbrev Code := Routine Width 10
abbrev Aux := Fin 9 → Word
abbrev main (i : Fin N) := Fin.castAdd 9 i
abbrev aux (i : Fin 9) := Fin.natAdd N i

variable {z : Aux} {u v : Triple} {k m limit : ℕ} {extra : Contact.Bank}


theorem put_left {R K F : ℕ} (u : Store R F) (z : Fin K → Word) (i : Fin R) (w : Word) :
    (u.extend z).put (Fin.castAdd K i) w = (u.put i w).extend z := by
  simp only [Store.put,Store.extend,Store.mk.injEq,and_true]
  funext p
  refine Fin.addCases (fun j => ?_) (fun j => ?_) p
  · by_cases h : j = i
    · subst j;simp
    simp [Function.update_of_ne h,Function.update_of_ne (fun e => h (Fin.castAdd_inj.mp e))]
  have ne : Fin.natAdd R j ≠ Fin.castAdd K i := by
    intro e
    have := congrArg Fin.val e
    simp at this;omega
  simp [Function.update_of_ne ne]

theorem put_right {R K F : ℕ} (u : Store R F) (z : Fin K → Word) (i : Fin K) (w : Word) :
    (u.extend z).put (Fin.natAdd R i) w = u.extend (Function.update z i w) := by
  simp only [Store.put,Store.extend,Store.mk.injEq,and_true]
  funext p
  refine Fin.addCases (fun j => ?_) (fun j => ?_) p
  · have ne : Fin.castAdd K j ≠ Fin.natAdd R i := by
      intro e
      have := congrArg Fin.val e
      simp at this;omega
    simp [Function.update_of_ne ne]
  by_cases h : j = i
  · subst j;simp
  have ne : Fin.natAdd R j ≠ Fin.natAdd R i := by
    intro e
    have := congrArg Fin.val e
    simp at this
    exact h (Fin.ext this)
  simp [Function.update_of_ne ne,Function.update_of_ne h]

@[simp] theorem main_get' (u : Triple) (z : Aux) (i : Fin N) :
    (u.extend z).reg (main i) = u.reg i := Banks.left_reg ..

@[simp] theorem aux_get (u : Triple) (z : Aux) (i : Fin 9) :
    (u.extend z).reg (aux i) = z i := Banks.right_reg ..

def Leads (z : Aux) (xs : List Item) (d : Span) :=
  z 1 = Exact.leaf xs d.lo ∧ z 2 = Exact.leaf xs d.hi

def seed (a : Contact.Bank) (z : Aux) : Contact.Bank :=
  Function.update (Function.update a (high 24) (z 1)) (high 25) (z 2)

def preload : Step Width 10 := .seq (.copy (aux 1) (main (middle (high 24))))
  (.copy (aux 2) (main (middle (high 25))))

abbrev jump := main (primary (port 27))

theorem preload_runs (s : State) (a b : Contact.Bank) (z : Aux) :
    (preload.toRoutine jump).Runs ((packScan s a b).extend z) ((packScan s (seed a z) b).extend z) 3 s.size := by
  refine (Step.sound _ _ ?_).1
  change preload.exec (((s.extend a).extend b).extend z) = some (((s.extend (seed a z)).extend b).extend z)
  have put (a : Contact.Bank) (i : Fin R_tp) (w : Word) :
      (((s.extend a).extend b).extend z).put (main (middle i)) w =
      ((s.extend (Function.update a i w)).extend b).extend z := by
    change (((s.extend a).extend b).extend z).put
      (Fin.castAdd 9 (Fin.castAdd R_tp (Fin.natAdd R_tp i))) w = _
    rw [put_left,put_left,put_right]
  simp only [preload,Step.exec,aux_get,put,Option.bind_some,seed]

theorem seed_at (h : Leads z xs d) (a : Contact.Bank) (g : Heap) : At ⟨seed a z,g⟩ xs d := by
  change seed a z (high 24) = _ ∧ seed a z (high 25) = _
  simpa [Leads,seed,Exact.high_ne (by decide : (24 : Fin 32) ≠ 25)] using h

inductive Move where
  | pause
  | split (inv : Bool) (m : ℕ)

def Move.children (d : Span) : Move → List Span
  | .pause => []
  | .split true m => [d.left m,d.right m]
  | .split false m => [d.right m,d.left m]

def record (z : Aux) (xs : List Item) : Move → Aux
  | .pause => Function.update z 6 .nil
  | .split inv m => Function.update (Function.update (Function.update z 4 (Exact.leaf xs (m-1)))
      5 (Exact.leaf xs m)) 6 (.scalar (if inv then 2 else 1))

def carry (inv : Bool) : Step Width 10 := .seqList [
  .copy (main (middle (high 16))) (aux 4), .copy (main (middle (high 17))) (aux 5),
  .const (if inv then 2 else 1) (aux 6)]

def parked : Step Width 10 := .clear (aux 6)

theorem carry_runs (inv : Bool) (br : Divided y xs m) :
    ((carry inv).toRoutine jump).Runs ((triple t y extra).extend z)
      ((triple t y extra).extend (record z xs (.split inv m))) 5 y.size := by
  obtain ⟨h1,h2⟩ := br
  change y.reg (high 16) = _ at h1
  change y.reg (high 17) = _ at h2
  refine (Step.sound _ _ ?_).1
  simp only [carry,Step.seqList,Step.exec,main_get',mid_get,h1,h2,Option.bind_some,record,
    show ∀ (a : Aux) i w, ((triple t y extra).extend a).put (aux i) w =
      (triple t y extra).extend (Function.update a i w) from fun _ _ _ => put_right ..]

theorem parked_runs (u : Triple) (z : Aux) (xs : List Item) :
    (parked.toRoutine jump).Runs (u.extend z) (u.extend (record z xs .pause)) 1 u.size :=
  (Step.sound _ _ (by simp [parked,Step.exec,aux,record,put_right])).1

end DCH.Unified.Merger.PhysMergerFinal.Start.Forward
