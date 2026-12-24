module

public import DCH.Merger.Machine.ScanPivotDynamicRestore
import Mathlib.Tactic

/-! A closed contact call reuses all untouched descriptors and installs both dynamic traversals. Their common bill uses the two distinct clocks in the contact trace. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical

namespace Gaps
open EqualityIndex Overlay Reestablish ReversePatch
variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
  {reuse : Point → Option ℕ} {csp handle : ℕ}
  {X : Finset Point} {w : Model I d X} {v : Model I d (I.side (!d)).toFinset}
  {t : ContactTrace v p L} {book : List Ordinary.Descriptor} {before k u : ℕ}



open Ordinary GuardIndex
variable {f g : List Descriptor} {i j : ℕ}

theorem closed_of_zone (phase : t.finish.Checked t.entry.storage (v.loc p) lo hi reuse csp)
    (left : lo.1∈forwardZone (I.side (!d)).toFinset (I.side d).toFinset v.G)
    (right : hi.1∈forwardZone (I.side (!d)).toFinset (I.side d).toFinset v.G) :
    Closed t := by
  obtain ⟨fr⟩ := phase.repair.fringe
  have outer {dir : Bool} {e : SiteEnd (I.side (!d)).toFinset (I.side d).toFinset v.G}
      {x : ℝ} (pick : Choice dir v.arc.main.certs v.arc.main.equalities x t.start.post.view.old.1 e)
      (hit : x∈forwardZone (I.side (!d)).toFinset (I.side d).toFinset v.G) :
      GuardIndex.key dir e.point.1≤GuardIndex.key dir x := by
    cases pick with
    | outside near => exact (owner_before dir _).trans near.2.1
    | inside _ _ _ _ no => contradiction
  have low := outer fr.first left
  have high := outer fr.last right
  constructor
  · rw [inward,fr.left]
    exact decide_eq_false (not_lt_of_ge low)
  · rw [inward,fr.right]
    exact decide_eq_false (not_lt_of_ge (neg_le_neg_iff.mp high))

def Repaired (t : ContactTrace v p L) (reuse : Point → Option ℕ)
    (f g f' g' : List Descriptor) (i' j' k : ℕ) :=
  ∃m n pre discard core post u,
    Front t f f' m i' ∧ Central t reuse t.scans.built core n u ∧
    g=pre++(discard++post) ∧ g'=pre++(core++post) ∧ k=m+n+3 ∧ j'≥u

theorem closed_contact (prior : v.Valid) (legal : LegalReplace I d p L) (gone : p∉L)
    (step : v.Step (v.loc p) L reuse csp (v.finish (v.loc p) L reuse (t.result lo hi)))
    (after : t.next.Valid) (call : t.Runs (v.loc p) lo hi reuse)
    (phase : t.finish.Checked t.entry.storage (v.loc p) lo hi reuse csp)
    (written : Direct.Installed t.write t.finish t.entry.storage v.moving.store.edge v.fixed.store
      v.fixed.tags t.entry.guide.contacts v.fixed.ports)
    (sealed_ : Closed t) (left : Fore v f i) (right : Rear v g j) :
    ∃f' g' i' j' k,Repaired t reuse f g f' g' i' j' k ∧ Fore t.next f' i' ∧ Rear t.next g' j' ∧
      k+i'+j'≤ i+j+10*L.length+23+20068*(t.result lo hi).time := by
  obtain ⟨_,_,_,up,first,cost⟩ := front prior after call written left
  obtain ⟨bs,_,_,_,down,live,bill⟩ := central prior legal gone step after call phase
  have same := down.closed sealed_.1 sealed_.2
  subst bs
  obtain ⟨_,_,_,_,end_,old,pay⟩ := restore prior legal gone step after phase written sealed_ right live
  have amount : t.scans.forward+t.scans.reverse≤(t.result lo hi).time := by
    change _≤t.work lo hi
    unfold ContactTrace.work Outcome.work
    omega
  exact ⟨_,_,_,_,_,⟨_,_,_,_,_,_,_,up,down,old,rfl,rfl,pay.2⟩,first,end_,by have := pay.1;omega⟩

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
