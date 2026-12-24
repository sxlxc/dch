module

public import DCH.Merger.Machine.CreateDirectory
public import DCH.Merger.Machine.HandleTable
import Mathlib.Tactic

/-! Joint initialization of both source threads, the permanent directory
and the coordinate ownership table before geometric publication. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SharedHandle.Creation
open PointerMachine FingerTree.Code FingerTree.Code.Flow SourceSplice Alignment
open scoped Classical

def alignment : Fragment := ⟨_,instruction Alignment.blocks,entry _ 0,entry _ 9,by
  exact Flow.halt Alignment.blocks (b:=9) rfl rfl ⟨fun _ => .nil,∅⟩⟩

def prepare := setup.seq alignment

private theorem effect_links {h k : Storage} {ns xs f w} (eff : Effect h k ns) (chain : Links h f xs w) (ne : f≠2) : Links k f xs w := by
  induction xs with
  | nil => trivial
  | cons p ps ih => exact ⟨eff.read _ _ _ chain.1 (.inr ne),ih chain.2⟩

private theorem effect_thread {h k : Storage} {ns xs root} (eff : Effect h k ns) (old : Thread h root xs) : Thread k root xs :=
  ⟨effect_links eff old.forward (by decide),effect_links eff old.backward (by decide),old.unique,eff.chain old.cells⟩

def Reserved (dir l r : ℕ) (A B : List Cell) :=
  [dir,l,r].Disjoint (addresses A B++(A++B).map Cell.base)

structure Prepared (n : Memory) (dir lh rh : ℕ) (A B : List Cell) (es : List Item) : Prop where
  roots : HullRefresh.Roots n dir lh rh A B
  directory : Directory n.heap dir (headers lh rh)
  stable : HullRefresh.StableRows n.heap dir [] (locate es) (A++B)
  initial : ∃ u, Outcome u n A B dir es ∧ lh∈u.heap.keys ∧ rh∈u.heap.keys ∧ dir∈u.heap.keys ∧ ∀ i∈addresses A B, i∈u.heap.keys
  reserved : Reserved dir lh rh A B
  cursor : Input n [] [] dir

theorem prepare_framed (m : Memory) (A B : List Cell) (lhs : m.regs 0=head A) (rhs : m.regs 1=head B)
    (a : Chain m.heap 1 A) (b : Chain m.heap 1 B) (nd : (addresses A B).Nodup)
    (left : Increasing A) (right : Increasing B) :
    ∃ dir lh rh n es, prepare.Runs m n (34*(A.length+B.length)+53) (m.heap.keys.card+A.length+B.length+3) ∧
      Prepared n dir lh rh A B es ∧ n.heap.keys.card≤m.heap.keys.card+A.length+B.length+3 ∧
      n.heap.keys=insert dir (insert rh (insert lh m.heap.keys)) ∪ (es.map Item.addr).toFinset ∧
      (∀ i∈[dir,lh,rh]++es.map Item.addr,i∉m.heap.keys) ∧
      ∀ i row,m.heap.lookup i=some row → i∉addresses A B → n.heap.lookup i=some row ∧ i∉es.map Item.addr := by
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
  refine ⟨dir,lh,rh,n,es,(Fragment.join first ar).weaken (by omega) (by omega),?_,?_,?_,?fresh,?frame⟩
  case fresh =>
    intro i member
    rcases List.mem_append.mp member with header|handle
    · exact private_ i header
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp handle
      exact fun old => out.fresh _ he (keys ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem old)))
  case frame =>
    intro i row lk away
    have saved := kept i row lk away
    refine ⟨lookup_of_fields (fun f => out.effect.read i f _ (by simp [FingerTree.Code.read,saved]) (.inl away)),?_⟩
    intro mem
    obtain ⟨e,he,eq⟩ := List.mem_map.mp mem
    exact out.fresh _ he (eq ▸ Finmap.mem_of_lookup_eq_some saved)
  · exact ⟨root,endpoints,out.stable sl.cells sr.cells,⟨u,out,alive (dd.parent false),alive (dd.parent true),alive (dd.header false),fun i hi => (List.mem_append.mp (by simpa [addresses] using hi : i∈A.map Cell.addr++B.map Cell.addr)).elim (sl.cells.live i) (sr.cells.live i)⟩,reservation,out.ready⟩
  · omega
  · rw [←keys]
    have members : (es.map Item.addr).toFinset⊆n.heap.keys := by
      intro v hv
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      obtain ⟨_,lk,_⟩ := fetch (out.ok e he).2.2.1
      exact Finmap.mem_of_lookup_eq_some lk
    have fresh_ : Disjoint u.heap.keys (es.map Item.addr).toFinset := Finset.disjoint_left.mpr (by
      intro v hv hv'
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv')
      exact out.fresh e he hv)
    exact (Finset.eq_of_subset_of_card_le (Finset.union_subset out.effect.keys members)
      (by rw [out.size,Finset.card_union_of_disjoint fresh_,List.toFinset_card_of_nodup out.handles,List.length_map])).symm


theorem prepare_run (m : Memory) (A B : List Cell) (lhs : m.regs 0=head A) (rhs : m.regs 1=head B)
    (a : Chain m.heap 1 A) (b : Chain m.heap 1 B) (nd : (addresses A B).Nodup)
    (left : Increasing A) (right : Increasing B) :
    ∃ dir lh rh n es, prepare.Runs m n (34*(A.length+B.length)+53) (m.heap.keys.card+A.length+B.length+3) ∧
      Prepared n dir lh rh A B es ∧ n.heap.keys.card≤m.heap.keys.card+A.length+B.length+3 ∧
      n.heap.keys=insert dir (insert rh (insert lh m.heap.keys)) ∪ (es.map Item.addr).toFinset := by
  obtain ⟨dir,lh,rh,n,es,go,ok,size,keys,_⟩ := prepare_framed m A B lhs rhs a b nd left right
  exact ⟨dir,lh,rh,n,es,go,ok,size,keys⟩

end DCH.Merger.Physical.SharedHandle.Creation
