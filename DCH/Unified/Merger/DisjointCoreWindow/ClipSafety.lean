module
public import DCH.Unified.Merger.DisjointCoreWindow.CenterSupport
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open DCH.JoinDelete.Physical (Directory)
open Scrubbing

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {zs : List SiteData}
open Filter

/-- With a nonempty packet no old cut becomes ineffective, including on a
demotion. This statement concerns effectiveness, not endpoint relocation. -/
theorem keeps_all (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi v)
    (edit : PerturbedEdit I K b p xs J G flip) (chords : Chords x b) (present : xs ≠ []) :
    ∀ᶠ τ in levels, expired x τ b ((painted τ J G).side b).toFinset = ∅ := by
  obtain ⟨_,_,_,_,_,_,st,_⟩ := out.state
  obtain ⟨_,_,_,_,_,_,_,live,_⟩ := st.history
  filter_upwards [splice_geometry out edit] with τ geom
  obtain ⟨view,tst,fresh⟩ := geom
  apply tst.nonempty_keeps live.graph chords
  simp [fresh,packet,present]

theorem safe_removal (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi v)
    (edit : PerturbedEdit I K b p xs J G flip) (chords : Chords x b) {gone : Finset Cut}
    (exact_ : ∀ᶠ τ in levels, gone = expired x τ b ((painted τ J G).side b).toFinset) :
    gone.card ≤ 1 ∧ (gone.Nonempty → xs = [] ∧ flip = false) ∧
      ∀ c ∈ gone, ∀ z ∈ x.lane b, z ≠ a.pivot → z.shortcut ≠ some c.addr := by
  obtain ⟨_,_,_,_,_,_,st,_⟩ := out.state
  obtain ⟨_,_,_,_,_,_,_,live,_⟩ := st.history
  obtain ⟨τ,⟨view,tst,_⟩,eq,call,_⟩ := ((splice_geometry out edit).and (exact_.and edit.geometry)).exists
  have mp := tst.lane (by simp : a.pivot ∈ [lo,a.pivot,hi])
  refine ⟨by rw [eq];exact expired_card live.graph tst.direction mp tst.old tst.valid,?_,?_⟩
  · intro hit
    have empty : xs = [] := by
      by_contra present
      obtain ⟨_,e,h⟩ := (exact_.and (keeps_all out edit chords present)).exists
      exact hit.ne_empty (e.trans h)
    exact ⟨empty,by cases edit <;> simp_all only [List.cons_ne_nil]⟩
  intro c mc z mz ne
  rw [eq] at mc
  apply surviving_unlinked tst.direction mc mz
  have dir := tst.direction
  have old : z.eval τ ∈ view.oldList := (tst.valid.before.inputs _).mpr (by
    rw [List.mem_toFinset,← dir.source];exact List.mem_map_of_mem mz)
  have diff : z.eval τ ≠ view.old := by
    have nodup := tst.valid.before.increasing.imp
      (show ∀ {a b : Point}, a.1 < b.1 → a ≠ b from fun lt e => lt.ne (congrArg Prod.fst e))
    have eq' := tst.valid.before.canonical
    rw [tst.old]
    intro e
    have points : (x.lane b).map (Loc.eval τ) = view.oldList := by
      rw [dir.source,eq']
      exact call.legal.side_canonical b
    rw [← points] at nodup
    exact ne (List.inj_on_of_nodup_map nodup mz mp e)
  apply (tst.valid.after.vertices _).mp
  simp only [SpliceView.oldList,List.mem_append,List.mem_singleton] at old
  simp only [SpliceView.newList,List.mem_append]
  tauto

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
