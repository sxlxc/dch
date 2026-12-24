module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.SpineCore.CutRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Ends
open DisjointCoreCreate.Bridge

variable {x : Data} {J : Inputs} {τ : Params}
  {d : Bool} {c : Cut} {a b l z : Loc}

theorem enter_guard (dir : BareDirection τ J x d) (ok : J.Legal)
    (pair : Consecutive (x.lane d) a b) (e : enter c.addr a b)
    (ml : l ∈ x.lane d) (run : ∀ v ∈ x.lane d, v.shortcut = some c.addr ↔
      (v.eval τ).1 ∈ Set.Ioo (l.eval τ).1 (z.eval τ).1) : a = l := by
  have adj := pair.eval (dir.source.trans (ok.side_canonical d))
  have mid := (run _ pair.mem.2).mp e.2
  have col : (a.eval τ).1 = (l.eval τ).1 := by
    apply le_antisymm
    · exact le_of_not_gt fun lt => e.1 (((run _ pair.mem.1).mpr
        ⟨lt,adj.2.2.1.trans mid.2⟩).trans e.2.symm)
    exact le_of_not_gt fun lt => mid.1.not_ge (adj.2.2.2 _ (vertex_of_lane dir ok ml) lt)
  have ord : ((x.lane d).map fun v => (v.eval τ).1).Pairwise (· < ·) :=
    List.pairwise_map.mpr (sorted dir ok)
  exact List.inj_on_of_nodup_map (ord.imp (fun hl => ne_of_lt hl)).nodup
    pair.mem.1 ml col

theorem leave_guard (dir : BareDirection τ J x d) (ok : J.Legal)
    (pair : Consecutive (x.lane d) a b) (e : leave c.addr a b)
    (mz : z ∈ x.lane d) (run : ∀ v ∈ x.lane d, v.shortcut = some c.addr ↔
      (v.eval τ).1 ∈ Set.Ioo (l.eval τ).1 (z.eval τ).1) : b = z := by
  have adj := pair.eval (dir.source.trans (ok.side_canonical d))
  have mid := (run _ pair.mem.1).mp e.2
  have col : (b.eval τ).1 = (z.eval τ).1 := by
    refine le_antisymm (adj.2.2.2 _ (vertex_of_lane dir ok mz) mid.2) ?_
    exact le_of_not_gt fun lt => e.1 (e.2.trans ((run _ pair.mem.2).mpr
      ⟨mid.1.trans adj.2.2.1,lt⟩).symm)
  have ord : ((x.lane d).map fun v => (v.eval τ).1).Pairwise (· < ·) :=
    List.pairwise_map.mpr (sorted dir ok)
  exact List.inj_on_of_nodup_map (ord.imp (fun hl => ne_of_lt hl)).nodup
    pair.mem.2 mz col

theorem owner_iff (dir : BareDirection τ J x d) (ok : J.Legal) (mc : c ∈ x.cuts d)
    (br : DisjointCore.Bracket (x.lane d) c l z) :
    ∀ v ∈ x.lane d, v.shortcut = some c.addr ↔
      (v.eval τ).1 ∈ Set.Ioo (l.eval τ).1 (z.eval τ).1 := by
  obtain ⟨_,ord,run⟩ := br.run.exists
  obtain ⟨a,first,ent⟩ := enter_of ord br.left br.neLeft run br.nonempty
  obtain ⟨b,last,ext⟩ := leave_of ord br.right br.neRight run br.nonempty
  obtain ⟨l',z',ml,mz,_,_,_,_,_,owners⟩ := dir.brackets c mc
  obtain rfl := enter_guard dir ok first ent ml owners
  obtain rfl := leave_guard dir ok last ext mz owners
  exact owners

theorem stored_bracket {K : Finset Point} {u : Name} (logic : BareLogical x J K u)
    (first : Consecutive (x.lane d) l a) (e : enter c.addr l a)
    (last : Consecutive (x.lane d) b z) (q : leave c.addr b z)
    (mc : c ∈ x.cuts d) : DisjointCore.Bracket (x.lane d) c l z := by
  have all : ∀ᶠ t in levels, (x.lane d).Pairwise (fun v w => (v.eval t).1 < (w.eval t).1) ∧
      l.shortcut ≠ some c.addr ∧ z.shortcut ≠ some c.addr ∧
      (c.left.point ∈ (x.lane d).map Loc.point → l.point = c.left.point) ∧
      (c.right.point ∈ (x.lane d).map Loc.point → z.point = c.right.point) ∧
      (∀ v ∈ x.lane d, v.shortcut = some c.addr ↔
        (v.eval t).1 ∈ Set.Ioo (l.eval t).1 (z.eval t).1) := by
    filter_upwards [logic.geometry] with t facts
    obtain ⟨pad,cert,_⟩ := facts
    have dir := cert.directions d
    obtain ⟨l',z',ml,mz,cl,cz,tl,tz,_,run⟩ := dir.brackets c mc
    obtain rfl := enter_guard dir pad.legal first e ml run
    obtain rfl := leave_guard dir pad.legal last q mz run
    exact ⟨sorted dir pad.legal,cl,cz,tl,tz,run⟩
  obtain ⟨_,_,cl,cz,tl,tz,_⟩ := all.exists
  exact ⟨first.mem.1,last.mem.2,cl,cz,tl,tz,⟨a,first.mem.2,e.2⟩,
    all.mono fun _ h => ⟨h.1,h.2.2.2.2.2⟩⟩

end Ends

end DCH.Unified.Merger.SpineCore.Init
