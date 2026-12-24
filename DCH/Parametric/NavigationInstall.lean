module

public import DCH.Parametric.NavigationResidentCreate
import Mathlib.Tactic

/-! Initialize a sibling or new root from its ordered physical children.
The fresh resident is ready for public queries and later edits. Every row
that was live before the call survives byte for byte. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationInstall
open PointerMachine HeapFrame BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Ref Kept)
open PagePackMachine (Forest)
open PageCollectMachine (items)
open NavigationCommit (core)
open Incremental.ResidentBase (emptyImage)
open scoped Classical

abbrev Mem := NavigationRepack.Mem
def program := Routine.seq 0 NavigationResidentCreate.program NavigationRepack.program

theorem install_runs {α : Type} (child slot : α→ℕ) (s : Mem) (fallback : RecordKeys.Item α) (xs : List (RecordKeys.Item α)) (arity : ℕ)
    {fb tag i w} (head : s.reg 17=w) (count : s.reg 40=.scalar (arity:ℝ)) (ne : xs≠[])
    (tip : Ref child (Arena.project s.heap) (.tip fallback) i)
    (stream : Forest child (Arena.project s.heap) w (xs.map RecordKeys.Page.tip))
    (bounds : ∀e∈xs,NavigationBuildMachine.Bounds child slot fb tag (Arena.project s.heap) e) :
    let st := (RecordKeys.Store.pack fallback xs arity).ret
    let N := NavigationTraversal.count st.dir
    ∃ u r d a ord nav side lo hi root,program.Runs s u (18*(600*xs.length+14)+18*(236*N+117)+88) (s.size+10+12*xs.length+6*N) ∧
      NavigationRepack.Resident u.heap r d a emptyImage 0 ord nav ∧ u.reg 45=.ptr r ∧ r∉s.heap.keys ∧
      NavigationRenewal.Source child slot id fb tag u.heap r st a root nav ∧ NavigationSidecar.At child slot fb tag (Arena.project u.heap) st side lo hi ∧
      NavigationBuildMachine.Bounds id (Function.update (fun _ : ℕ => 0) r lo) fb tag (Arena.project u.heap) (PageResidentMachine.item r st.dir) ∧
      HierarchySeekMachine.Held (Arena.project u.heap) a 3 (.ptr side) ∧ (∃ hdr,u.heap.lookup d=some hdr ∧ hdr 4=w) ∧ ord.length≤1+12*xs.length ∧ nav.length≤4+6*N ∧
      u.size=s.size+4+ord.length+nav.length ∧ (∀j∈s.heap.keys,u.heap.lookup j=s.heap.lookup j) ∧
      (∀j∈s.heap.keys,j∉ord ∧ j∉nav ∧ j≠r ∧ j≠d ∧ j≠a) ∧
      Kept (Arena.project s.heap) (core (Arena.clearedRows u.heap ord) r d a nav) := by
  let st := (RecordKeys.Store.pack fallback xs arity).ret
  let N := NavigationTraversal.count st.dir
  obtain ⟨t,r,d,a,term,mk,size,seed,res,_,_,arity_,hd,link,_,keys,old,fresh,_⟩ := NavigationResidentCreate.create_runs s w head
  have kept : Kept (Arena.project s.heap) (core t.heap r d a []) := by
    rw [NavigationPageArena.flat];intro j row rd
    have live : j∈s.heap.keys := (Arena.project_keys s.heap) ▸ Finmap.mem_of_lookup_eq_some rd
    have nr : j≠r := fun eq => fresh r (by simp) (eq ▸ live)
    have nd : j≠d := fun eq => fresh d (by simp) (eq ▸ live)
    have na : j≠a := fun eq => fresh a (by simp) (eq ▸ live)
    simp only [Arena.clearedRows_lookup,List.mem_cons,List.not_mem_nil,or_false,nr,nd,na,↓reduceIte,Arena.project_lookup,old j live]
    simpa only [Arena.project_lookup] using rd
  obtain ⟨u,ord,nav,side,lo,hi,root,build,ptr,_,_,res',state,source,side_,cached,publication,len,lim,sz,fixed,frame,separate,f4⟩ :=
    NavigationRepack.repack_runs child slot id (fun _ : ℕ => 0) t r fallback xs arity [] [] seed hd
      (fun bad => (ne bad).elim) res (arity_.trans count) (tip.mono kept) (stream.mono kept)
      (fun e mem => (bounds e (by simpa [ne] using mem)).mono kept)
  obtain ⟨desc,rec_,edge⟩ := link
  obtain ⟨hdr,stored,_⟩ := state.receipt.head
  have desc_4 : hdr 4=w := (show hdr 4=desc 4 by simpa [stored,rec_] using f4).trans edge
  have stay (j) (mem : j∈s.heap.keys) : u.heap.lookup j=s.heap.lookup j := by
    obtain ⟨row,at_⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
    have nr : j≠r := fun eq => fresh r (by simp) (eq ▸ mem)
    exact (frame j row nr (fun eq => fresh d (by simp) (eq ▸ mem))
      (fun eq => fresh a (by simp) (eq ▸ mem)) (by simp) ((old j mem).trans at_)).trans at_.symm
  have whole := Routine.seq_runs 0 mk build
  refine ⟨u,r,d,a,ord,nav,side,lo,hi,root,whole.mono ?_ ?_,state,res',fresh r (by simp),source,side_,cached.changeSlot (by simp [PageResidentMachine.item]),publication,
    ⟨_,stored,desc_4⟩,len,lim,?_,stay,?_,?_⟩
  · change 30+1+(4*0+18*(600*xs.length+14)+4*0+18*(236*N+117)+57)≤18*(600*xs.length+14)+18*(236*N+117)+88;omega
  · change max (s.size+4) (max t.size (t.size-0+1+12*xs.length+5+6*N))≤s.size+10+12*xs.length+6*N;omega
  · simp only [List.length_nil,Nat.add_zero] at sz;omega
  · intro j mem
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
    have live : j∈(Arena.clearedRows t.heap []).keys := Finmap.mem_of_lookup_eq_some (show (Arena.clearedRows t.heap []).lookup j=some row by simpa only [Arena.clearedRows_lookup,List.not_mem_nil,ite_false] using (old j mem).trans rd)
    exact ⟨(separate j live).1,(separate j live).2,fun eq => fresh r (by simp) (eq ▸ mem),fun eq => fresh d (by simp) (eq ▸ mem),fun eq => fresh a (by simp) (eq ▸ mem)⟩
  · change core (Arena.clearedRows u.heap ord) r d a nav=core t.heap r d a [] at fixed
    rw [fixed];exact kept

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationInstall
