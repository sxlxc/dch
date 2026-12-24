module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanReframe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

namespace Region
variable {f g h : Heap} {xs ys : List ℕ}

theorem compose (a : Region h g xs) (b : Region g f ys) : Region h f (xs ++ ys) := by
  refine ⟨List.nodup_append.mpr ⟨a.unique,b.unique,?_⟩,?_,?_,fun _ _ lk => a.keep _ _ (b.keep _ _ lk)⟩
  · rintro i m _ n rfl
    exact a.free _ m ((b.domain _).mpr (.inl n))
  · intro i m
    exact (List.mem_append.mp m).elim
      (fun n bad => a.free _ n ((b.domain _).mpr (.inr bad))) (b.free _)
  intro i
  rw [a.domain,b.domain,List.mem_append,or_assoc]

theorem unique_base (a : Region h f xs) (b : Region h g xs) : f = g := by
  apply Finmap.ext_lookup
  intro i
  by_cases m : i ∈ xs
  · rw [Finmap.lookup_eq_none.mpr (a.free i m),Finmap.lookup_eq_none.mpr (b.free i m)]
  by_cases live : i ∈ h
  · exact (Refine.projected a i (((a.domain _).mp live).resolve_left m)).trans
      (Refine.projected b i (((b.domain _).mp live).resolve_left m)).symm
  rw [Finmap.lookup_eq_none.mpr (fun mf => live ((a.domain _).mpr (.inr mf))),
      Finmap.lookup_eq_none.mpr (fun mg => live ((b.domain _).mpr (.inr mg)))]

theorem cardinality (a : Region h f xs) : h.keys.card = xs.length + f.keys.card := by
  obtain ⟨_,sp,keys⟩ := a.split
  rw [sp.eq,rows_union_card sp.sep,keys,List.toFinset_card_of_nodup a.unique]

end Region

namespace Refine
open GuardWindowBridge Schedule
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {x : Data} {h base : Heap} {loc : Point → Loc} {limit : ℕ}
  {js jobs : List (Job S T H)} {done : List SiteData} {input initial : Triple}
  {W : EdgeWindows S (discretize T H)} {events prior : List Event} {fees : List ℕ}

theorem ScanFrame.region (fr : ScanFrame base input js done events) :
    Region input.heap base (footprint js []) := by
  obtain ⟨⟨s,a,b,_,rfl,⟨_,sp,keys⟩,nd,_⟩,_⟩ := fr
  exact Region.of_split sp keys nd

theorem Visit.inventory (seen : Visit x sd τ h loc limit W initial jobs [] prior input js done events fees)
    (init : ScanFrame base initial jobs [] prior) :
    ∃ frame ids, Region frame base (ids ++ done.flatMap SiteData.ids) ∧
      ids.length + 9 * probes js ≤ 9 * probes jobs ∧ ScanFrame frame input js done events ∧
      ∃ fresh batch, events = fresh ++ prior ∧ ids.Perm (batch ++ fresh.flatMap eventRows) ∧
        2 * batch.length = 5 * fresh.length ∧ ∀ item ∈ fresh, DividerAt h frame item := by
  induction seen with
  | start => exact ⟨base,[],⟨by simp,by simp,by simp,fun _ _ lk => lk⟩,by simp,init,[],[],rfl,.refl _,rfl,by simp⟩
  | @next s js done events fees t more pending later k cost seen turn ih =>
    obtain ⟨old,ids,grow,room,pre,oldEvents,oldBatch,rfl,oldPerm,oldCount,oldLive⟩ := ih
    have dec := turn.progress.decrease
    obtain ⟨j,tail,rfl,e,_,parked,rfl,ans⟩ := turn.physical
    have eq : old = e.base := by
      apply pre.region.unique_base
      rw [show s.heap = e.state.heap from congrArg Store.heap e.packed]
      obtain ⟨⟨_,sp,keys⟩,nd,_⟩ := e.layout
      exact Region.of_split sp keys nd
    subst old
    obtain ⟨frame,news,new,len,⟨fresh,batch,eq,shape,num,rd⟩,⟨layout,clean,log⟩⟩ := ans.reframe e.src e.layout e.log
    have count : later.length ≤ (oldEvents ++ prior).length + 2 := by cases ans <;> simp
    refine ⟨frame,news ++ ids,?_,?_,⟨layout,?_,log⟩,fresh ++ oldEvents,batch ++ oldBatch,
      by simpa using eq,?_,by simp only [List.length_append];omega,?_⟩
    · rw [List.flatMap_append]
      apply (new.compose grow).perm
      apply List.perm_iff_count.mpr
      intro i
      simp only [List.count_append]
      omega
    · rw [List.length_append];omega
    · intro z m
      exact (List.mem_append.mp m).elim (clean _) (fun n => (e.retained _ n).mono new.keep)
    · rw [shape,List.flatMap_append]
      apply List.perm_iff_count.mpr
      intro i
      simp only [List.count_append,oldPerm.count_eq i]
      omega
    intro item m
    exact (List.mem_append.mp m).elim (rd _) (fun n => (oldLive _ n).mono new.keep)

theorem Visit.frame (seen : Visit x sd τ h loc limit W initial jobs [] prior input js done events fees)
    (init : ScanFrame base initial jobs [] prior) :
    ∃ frame ids, Region frame base (ids ++ done.flatMap SiteData.ids) ∧
      ids.length + 9 * probes js ≤ 9 * probes jobs ∧ ScanFrame frame input js done events := by
  obtain ⟨frame,ids,grow,le,pre,_⟩ := seen.inventory init
  exact ⟨frame,ids,grow,le,pre⟩

end Refine
end DCH.Unified.Merger.TwoPhaseEngine
