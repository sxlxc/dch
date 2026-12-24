module

public import DCH.Merger.CreateForwardWings
public import DCH.Merger.MixedSlab
import Mathlib.Tactic

/-! One link from a clipped vertex to the last station at or before its column. A contact between the two saved neighbours puts this station inside the bounded guard interval. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex Historical
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

local notation "Endpoint" => SiteEnd S T H
local notation "Gap" => MarkerGap S T H
variable {p q r : SiteEnd S T H} {tab : CandidateTable S}

namespace Historical
variable {V : Finset Point} {K : Finset Shortcut} {oldTab : CandidateTable V}
  {i j t y : SiteEnd S V H} {l r' : Point} {v : SpliceView}
  {all_ : Sites tab t y} {part : all_.Local i j} {prior : Opposite (K:=K) oldTab all_.bands}
local notation "Old" => SiteEnd S V H

variable {z e : SiteEnd S V H} {x : ℝ}

structure Sites.Landing {a b : Old} (s : Sites tab a b) (x : ℝ) (z : Old) : Prop where
  mem : z∈a::s.records
  le : z.point.1≤x
  last : ∀c∈a::s.records,c.point.1≤x → c.point.1≤z.point.1

theorem Sites.Landing.unique (f : all_.Landing x z) (g : all_.Landing x e) : z=e :=
  SiteEnd.column_injective (le_antisymm (g.last _ f.mem f.le) (f.last _ g.mem g.le))

theorem Sites.Local.live_mem (w : all_.Local i j)
    (mem : z∈t::all_.records) (pos : z.point.1∈Icc i.point.1 j.point.1) :
    z∈i::w.live.records := by
  have eq (le : z.point.1≤ i.point.1) : z=i := SiteEnd.column_injective (le_antisymm le pos.1)
  rw [w.same,Sites.append_records,Sites.append_records] at mem
  rcases List.mem_cons.mp mem with rfl|mem
  · exact List.mem_cons.mpr (.inl (eq w.before.order))
  rcases List.mem_append.mp mem with early|mem
  · exact List.mem_cons.mpr (.inl (eq (w.before.record_range _ early).2))
  rcases List.mem_append.mp mem with at_|late
  · exact List.mem_cons_of_mem _ at_
  · exact (pos.2.not_gt (w.after.record_range _ late).1).elim

theorem Sites.Local.station_bound (w : all_.Local i j)
    (edit : v.Valid V T) (left : v.leftEnd=some l) (right : v.rightEnd=some r')
    (early : Choice false all_.certs all_.equalities l.1 v.old.1 i)
    (late : Choice true all_.certs all_.equalities r'.1 v.old.1 j)
    (cuts : ∀h∈H,h.Local (upperClosure S) (upperClosure V))
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun g => g.extent (upperClosure V))) :
    w.live.records.length≤24 := by
  rw [Sites.record_count]
  exact w.live.twenty_four edit left right all_.certs all_.equalities w.indexed early.guardCase
    (late.guardCase.imp_right fun h => neg_le_neg_iff.mp h) cuts
    (by rw [Finset.union_comm];exact gp) dis.symm sep all_.apart

theorem Sites.Landing.between (f : all_.Landing x z) (w : all_.Local i j)
    (early : Nearest false all_.certs all_.equalities i l.1)
    (late : Nearest true all_.certs all_.equalities j r'.1)
    (pos : x∈Icc l.1 r'.1) : z∈i::w.live.records := by
  have a : i.point.1≤l.1 := (owner_before false i).trans early.2.1
  have b : r'.1≤j.point.1 := neg_le_neg_iff.mp ((owner_before true j).trans late.2.1)
  exact w.live_mem f.mem ⟨f.last i ((all_.index i).mp early.1) (a.trans pos.1),f.le.trans (pos.2.trans b)⟩

end Historical

end DCH.Merger
