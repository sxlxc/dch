module

public import DCH.Merger.Machine.ScanPivotJoinBorder
import Mathlib.Tactic

/-! A direct activation invoice is paid inside each priority-coded strike. The newly visible output consumes prior hidden-vertex credit. The clamp affects only invalid input states. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open PaperReplace.Extended (Domain)
open Symbolic Filter

variable {I : Inputs} {d : Bool} {p : Point} {L : List Point} {f : Rim.Frame} {R : Finset Point}
  {w : Bordered.State f} {loc : LocatorTable} {r : CallResult (Bordered.State f)}
local notation "J" => I.replace d p L

def upkeep := 6000*callRate 125
def startup := 6000*endowment 125 + upkeep

def bank (w : Bordered.State f) :=
  6000 * min (Bordered.potential w) (endowment 125 *
    ((f.pad w.inputs).left.length+(f.pad w.inputs).right.length)) + upkeep*concealed w.inputs

theorem reserve_le (w : Bordered.State f) :
    bank w ≤ startup*((f.pad w.inputs).left.length+(f.pad w.inputs).right.length) := by
  rw [bank,startup,Nat.add_mul,Nat.mul_assoc]
  refine Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_right ..))
    (Nat.mul_le_mul_left _ ?_)
  obtain ⟨a,b⟩ := f.length w.inputs
  unfold concealed
  omega

theorem reserve_eq (ok : Bordered.rep w I loc) :
    bank w=6000*Bordered.potential w + upkeep*concealed I := by
  obtain ⟨rfl,ok,_⟩ := ok
  rw [bank,min_eq_left (show Bordered.potential w ≤ _ from Model.Valid.funds ok 125)]

private theorem account {k old new v n m u a : ℕ}
    (cost : k+new≤old+v*(1+n+m)) (kept : u+m≤a+1+n) :
    k+(new+v*u) ≤ old+v*a+2*v*(1+n) := by
  have banked := Nat.mul_le_mul_left v kept
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one] at banked
  rw [Nat.mul_add,Nat.mul_add v 1,Nat.mul_one] at cost
  rw [Nat.mul_assoc 2,Nat.mul_add v 1,Nat.mul_one]
  omega

def charged (w : Bordered.State f) (d : Bool) (id : ℕ) (L : List Point)
    (r : CallResult (Bordered.State f)) (k : ℕ) :=
  Traced w d id L r ∧ k=6000*r.time+charge w.store d

theorem paid (h : f.Suitable R) (ok : Bordered.rep w I loc) (old : Domain R I)
    (legal : LegalReplace I d p L) (new_ : Domain R (J)) (gone : p∉L)
    (run : (Bordered.ops f).replace w d (loc.locate p) L r) :
    (∃k,charged w d (loc.locate p) L r k) ∧ ∀k,charged w d (loc.locate p) L r k →
      k+bank r.state≤bank w+2*upkeep*(1+L.length) := by
  obtain ⟨next,post⟩ := Bordered.replace_correct h ok old legal new_ run
  obtain ⟨trace,cost⟩ := border h ok old legal new_ gone run
  refine ⟨⟨_,trace,rfl⟩,?_⟩
  rintro _ ⟨_,rfl⟩
  rw [reserve_eq ok,reserve_eq post.valid]
  rw [post.ordered,List.length_map] at cost
  exact account cost (released legal)

def activation : Augment.Meter where
  rate := 2*upkeep
  extra _ := bank
  charged _ := charged
  calls _ := by
    filter_upwards with s
    intro I Y H K d p L w loc raw U B _ _ eq gone legal dom dom' rep run
    rw [←eq] at dom'
    exact paid s.cover rep dom legal dom' gone run

theorem cap (s : Specialized.Setting) (v : Concrete s) :
    activation.extra s v.core.raw ≤ startup*v.size := by
  refine (reserve_le _).trans (Nat.mul_le_mul_left _ ?_)
  unfold Labelled.Manager.size Labelled.Core.size
  omega

end DCH.Merger.Physical.PaperReplace.Direct.Junction
