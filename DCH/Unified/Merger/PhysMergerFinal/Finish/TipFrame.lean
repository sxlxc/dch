module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ShortenBoth
import Mathlib.Tactic

/-! The three changed rows are distinct. Read the resulting symbolic
definition, guard pointer and clear mark directly from the new heap. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}

namespace Shorten
open Set DisjointCoreCreate.Bridge SpineCore.Init.Ends
variable {x : Data} {c : Cut} {l r v : Loc} {τ : Params} {A B : Inputs}

open TieBookWrapper (Row)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete
variable {g : Heap} {m : Tip.Scratch} {u' : Loc}


private theorem disjoint {i : ℕ} {row : Row} {f : Fin 10} {q : TaggedPoint} {j a : ℕ}
    (rd : g.lookup i = some row) (ptr : row f = .ptr a)
    (pt : g.lookup j = some (cutPointRow q)) : i ≠ j := by
  rintro rfl
  obtain rfl := Option.some.inj (rd.symm.trans pt)
  exact Cut.no_ptr ptr

private theorem apart (pin : PinnedLane x g b) (mv : v ∈ x.lane b) (mc : c ∈ x.cuts b) :
    v.addr ≠ c.addr ∧ v.addr ≠ c.left.cache ∧ v.addr ≠ c.right.cache := by
  obtain ⟨pre,tail,e⟩ := List.append_of_mem mv
  obtain ⟨row,lk,next,cache,_⟩ := pin.links _ _ _ e
  obtain ⟨⟨lo,hi⟩,_,_,_,_,head,rd,_,right,_⟩ := pin.pins _ _ mc
  refine ⟨?_,disjoint lk cache lo,disjoint lk cache hi⟩
  intro eq
  rw [eq] at lk
  obtain rfl := Option.some.inj (lk.symm.trans rd)
  cases tail with
  | nil => rw [next] at right;contradiction
  | cons y ys =>
    have m : y ∈ x.lane b := by simp [e]
    obtain ⟨_,_,cut⟩ := List.append_of_mem m
    obtain ⟨_,point,_,ref,_⟩ := pin.links _ _ _ cut
    apply disjoint point ref hi
    exact Word.ptr.inj (next.symm.trans right)

private theorem distinct (w : Work root I J K G u b flip p xs h f s out)
    (mc : c ∈ w.data.cuts b) : c.left.cache ≠ c.right.cache := by
  obtain ⟨_,_,_,live,_⟩ := (before w).physical
  obtain ⟨k,mk,_,l,r⟩ := w.post.model.cuts b _ mc
  have simple := live.graph.cut_unique (CutList.retained_mem.mp mk).1
  rw [l,r]
  exact fun eq => (List.nodup_cons.mp (List.nodup_cons.mp simple).2).1 (by simp [eq])

structure Changed (g h : Heap) (east : Bool) (c : Cut) (v : Loc) : Prop where
  defs : SpineFront.Definitions h (move east c v)
  header : ∃ row, g.lookup c.addr = some row ∧ row 0 = .ptr c.left.cache ∧
    row 1 = .ptr c.right.cache ∧
    h.lookup c.addr = some (Function.update row (nearField east) (.ptr v.cache))
  loc : ∃ row, g.lookup v.addr = some row ∧ row 7 = .ptr c.addr ∧ row 2 = .ptr v.cache ∧
    h.lookup v.addr = some (Function.update row 7 .nil)

theorem changed (w : Work root I J K G u b flip p xs h f s out)
    (mc : c ∈ w.data.cuts b) (pos : Place w.data b east c l r v)
    (pin : PinnedLane w.data g b) : Changed g (installed g east c v) east c v := by
  obtain ⟨diff,nl,nr⟩ := apart pin pos.live mc
  obtain ⟨⟨lo,hi⟩,_,_,_,_,head,rd,left,right,_⟩ := pin.pins _ _ mc
  have lne := disjoint rd left lo
  have rne := disjoint rd right hi
  have cne := distinct w mc
  have ne : v.addr ≠ (tip east c).cache := by cases east;exact nr;exact nl
  have sep : c.addr ≠ (tip east c).cache := by cases east;exact rne;exact lne
  refine ⟨?_,⟨_,rd,left,right,?_⟩,?_⟩
  · have saved : (installed g east c v).lookup (tip east c).cache = some (cutPointRow v.point) := by
      rw [installed,updField_lookup_ne _ _ (mt Option.some.inj ne),
        updField_lookup_ne _ _ (mt Option.some.inj sep),Finmap.lookup_insert]
    cases east
    · exact ⟨(untouched (east:=false) nl.symm lne.symm cne).trans lo,saved⟩
    exact ⟨saved,(untouched (east:=true) nr.symm rne.symm cne.symm).trans hi⟩
  · rw [installed,updField_lookup_ne _ _ (mt Option.some.inj diff)]
    apply updField_lookup_self
    rwa [Finmap.lookup_insert_of_ne _ sep]
  obtain ⟨_,_,e⟩ := List.append_of_mem pos.live
  obtain ⟨row,lk,_,cache,_,owner⟩ := pin.links _ _ _ e
  obtain ⟨_,ord,_⟩ := pos.bracket.run.exists
  have nd : (w.data.lane b).Nodup := ord.imp fun lt eq => lt.ne (by rw [eq])
  have tag : row 7 = optPtr v.shortcut := by
    cases east
    · exact (owner.right nd pos.edge).resolve_right fun bad =>
        pos.bracket.neRight (bad.2.2.trans pos.mark)
    exact (owner.left nd pos.edge).resolve_right fun bad =>
      pos.bracket.neLeft (bad.2.2.trans pos.mark)
  rw [pos.mark] at tag
  refine ⟨row,lk,tag,cache,?_⟩
  rw [installed]
  apply updField_lookup_self
  rwa [updField_lookup_ne _ _ (mt Option.some.inj diff.symm),Finmap.lookup_insert_of_ne _ ne]

theorem Changed.symbolic (a : Changed g h east c v) :
    SymbolicCreate.SymShortcutRow h c.addr (move east c v).symbolic := by
  obtain ⟨row,_,left,right,lk⟩ := a.header
  refine ⟨_,_,_,lk,?_,?_,Cut.tagged a.defs.1,Cut.tagged a.defs.2⟩
  · cases east <;> simp +decide [move,nearField,left]
  cases east <;> simp +decide [move,nearField,right]

end Shorten
end DCH.Unified.Merger.PhysMergerFinal.Finish
