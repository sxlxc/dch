module
public import DCH.Unified.Merger.DisjointCoreFront.Payment
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open DCH.Merger.Physical BridgeCode MergerReplace MergerCharges CertRefine
open Historical Overlay GuardIndex

/-- The coordinate comparison lets the historical table live in the perturbed plane. -/
inductive Consumed (J : Inputs) (b : Bool) (q : Point) : Prop
  | selection {S V T : Finset Point} {G K : Finset Shortcut}
      {table : CandidateTable S} {tab : CandidateTable V} {i j u w : SiteEnd S V G}
      {all : Sites table u w} (part : all.Local i j)
      {v : SpliceView} (edit : v.Valid V T) {l r : Point}
      (left : v.leftEnd = some l) (right : v.rightEnd = some r)
      (lo : Choice false all.certs all.equalities l.1 v.old.1 i)
      (hi : Choice true all.certs all.equalities r.1 v.old.1 j)
      (core : Opposite (K:=K) tab part.live.bands) (c : PointCertificate V S K)
      (record : .selected c ∈ core.ends) (image : q ∈ J.side b → c.origin ∈ T)

theorem Consumed.absent {J b q} (a : Consumed J b q) : q ∉ J.side b := by
  cases a with
  | selection part edit left right lo hi core c record image =>
    exact fun m => (part.consumed_selection edit left right lo hi core c record).2 (image m)

variable {I J : Inputs} {b : Bool} {q : Point} {L : List Point} {old new D : Finset Point}

theorem consumedCredit (a : Consumed J b q) (m : q ∈ I.side b) :
    departureCredit I J b old new factor q := by
  have yes := List.mem_toFinset.mpr m
  have no : q ∉ (J.side b).toFinset := fun h => a.absent (List.mem_toFinset.mp h)
  unfold departureCredit phase
  rw [ite_eq_left no,ite_eq_right (not_not.mpr yes)]
  split_ifs <;> simp [Phase.credit]

def consumedOrigins (I J : Inputs) (L : List Point) (old new : Finset Point)
    (b : Bool) (D : Finset Point) :=
  ∀ q ∈ D, q ∉ L ∧ ((q ∈ I.side b ∧ Consumed J b q) ∨ departureCredit I J b old new factor q)

theorem consumedOrigins.charges (a : consumedOrigins I J L old new b D) :
    Ledger.Charges I J L old new b D := by
  intro q m
  obtain ⟨free,k⟩ := a _ m
  exact ⟨free,k.elim (fun e => consumedCredit e.2 e.1) id⟩

end DCH.Unified.Merger.DisjointCoreBack
