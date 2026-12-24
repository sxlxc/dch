module

public import DCH.Merger.Machine.CreatePublic
import all DCH.Merger.Machine.CreateHandles
import Mathlib.Tactic

/-! Recover separation of the directory and both source headers from the actual three allocations before alignment. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Creation
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice Alignment
open scoped Classical

private theorem header_distinct {h k : Storage} {dir lh rh : ℕ}
    (cap : k.keys.card=h.keys.card+3) (keys : k.keys=insert dir (insert rh (insert lh h.keys))) :
    ∀d,headers lh rh d≠dir := by
  intro d eq
  have live : dir∈insert rh (insert lh h.keys) := by
    rw [←eq]
    cases d <;> simp [headers]
  rw [keys,Finset.insert_eq_of_mem live] at cap
  have x := Finset.card_insert_le rh (insert lh h.keys)
  have y := Finset.card_insert_le lh h.keys
  omega

theorem prepare_distinct (m : Memory) (A B : List Cell) (lhs : m.regs 0=head A) (rhs : m.regs 1=head B)
    (a : Chain m.heap 1 A) (b : Chain m.heap 1 B) (nd : (addresses A B).Nodup)
    (left : Increasing A) (right : Increasing B) :
    ∃ dir lh rh n es, prepare.Runs m n (34*(A.length+B.length)+53) (m.heap.keys.card+A.length+B.length+3) ∧
      Prepared n dir lh rh A B es ∧ n.heap.keys.card≤m.heap.keys.card+A.length+B.length+3 ∧
      (∀d,headers lh rh d≠dir) := by
  obtain ⟨dir,lh,rh,u,first,regs,dd,sl,sr,cap,hl,hr,_,keys,private_,kept⟩ := setup_framed m A B lhs rhs a b nd
  obtain ⟨n,es,run,out⟩ := Alignment.build A B u regs sl.cells sr.cells left right nd
  have ar : alignment.Runs u n _ _ := run
  have l' := effect_thread out.effect sl
  have r' := effect_thread out.effect sr
  have endpoints : Directory n.heap dir (headers lh rh) := ⟨fun d => out.effect.read _ _ _ (dd.header d)
    (.inr (by cases d <;> decide)),fun d => out.effect.read _ _ _ (dd.parent d) (.inl (by cases d <;> assumption))⟩
  have root : HullRefresh.Roots n dir lh rh A B := ⟨out.ready.directory,endpoints.header false,endpoints.header true,l',r'⟩
  have alive {a : ℕ} {f : Fin 9} {w : Word} (r : FingerTree.Code.read u.heap a f=some w) : a∈u.heap.keys := by
    obtain ⟨_,lk,_⟩ := fetch r; exact Finmap.mem_of_lookup_eq_some lk
  have reservation : Reserved dir lh rh A B := by
    intro i hi member
    apply private_ i hi
    rcases List.mem_append.mp member with sh|ba
    · rw [addresses,List.map_append] at sh
      exact (List.mem_append.mp sh).elim (a.live _) (b.live _)
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ba
      have data : HasPayload m.heap q := (List.mem_append.mp hq).elim (Chain.hasPayload a) (Chain.hasPayload b)
      obtain ⟨_,lk,_,_⟩ := data.2
      exact Finmap.mem_of_lookup_eq_some lk
  have actual := ar.last_size
  refine ⟨dir,lh,rh,n,es,(Fragment.join first ar).weaken (by omega) (by omega),?_,by omega,
    header_distinct (h:=m.heap) (k:=u.heap) cap keys⟩
  exact ⟨root,endpoints,out.stable sl.cells sr.cells,⟨u,out,alive (dd.parent false),alive (dd.parent true),alive (dd.header false),fun i hi => (List.mem_append.mp (by simpa [addresses] using hi : i∈A.map Cell.addr++B.map Cell.addr)).elim (sl.cells.live i) (sr.cells.live i)⟩,reservation,out.ready⟩

end DCH.Merger.Physical.SharedHandle.Creation
