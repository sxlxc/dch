module

public import DCH.JoinDelete.ExtractorInstallBatch
import Mathlib.Tactic

/-! Publish the recreated merger directory and the replacement extractor
leaf, then return the pending report and detached pivot from the parent.
No scratch records are allocated by publication. -/

@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorInstall
open PointerMachine FingerTree.Code Merger Merger.Physical Merger.Physical.BridgeCode SourceSplice
open ExtractorMove (Mem Code)
open scoped Classical

def begin_ : Code := ops [.read 15 2 13,.read 0 3 9,.read 9 8 9,.write 13 0 9,.write 11 1 0,
  .read 13 2 8,.write 11 2 8,.assignment (.clear 3),.assignment (.clear 1),.assignment (.copy 11 14)]
def finish : Code := ops [.write 11 8 3,.read 13 6 0,.read 13 7 2,.assignment (.copy 13 12)]
def program : Routine 16 9 := .seq 0 (begin_.code 0) (.seq 0 loop (finish.code 0))

theorem AfterList.copy {h k owner prev xs} (old : AfterList h owner prev xs)
    (keep : ∀ i∈xs.flatMap Binding.rows,k.lookup i=h.lookup i) : AfterList k owner prev xs := by
  induction xs generalizing prev with
  | nil => trivial
  | cons e xs ih => exact ⟨old.1.copy (fun i hi => keep i (List.mem_append_left _ hi)),ih old.2 (fun i hi => keep i (List.mem_append_right _ hi))⟩

structure Published (h : Storage) (root owner dir count : ℕ) (xs : List Binding) : Prop where
  merger : FingerTree.Code.read h root 0=some (.ptr dir)
  count_ : FingerTree.Code.read h owner 2=some (.scalar count)
  first : FingerTree.Code.read h owner 1=some (headOf Binding.leaf xs)
  final_ : FingerTree.Code.read h owner 8=some (last .nil xs)
  occurrences : AfterList h owner .nil xs

theorem program_runs (m : Mem) (e : Binding) (xs : List Binding) (root owner dir count pivot : ℕ) (report : Word)
    (ready : BeforeList m.heap (e::xs)) (distinct : ((e::xs).flatMap Binding.rows).Nodup)
    (parent : m.reg 15=.ptr e.parent) (leaf : m.reg 0=.ptr e.leaf) (own : m.reg 11=.ptr owner)
    (header : FingerTree.Code.read m.heap e.parent 2=some (.ptr root)) (locator : FingerTree.Code.read m.heap e.handle 8=some (.ptr dir))
    (size : FingerTree.Code.read m.heap root 2=some (.scalar count)) (held : FingerTree.Code.read m.heap root 6=some report)
    (saved : FingerTree.Code.read m.heap root 7=some (.ptr pivot)) (live : owner∈m.heap.keys)
    (ne : root≠owner) (parentOutside : root∉(e::xs).flatMap Binding.rows) (ownerOutside : owner∉(e::xs).flatMap Binding.rows) :
    ∃ n,program.Runs m n (40*(e::xs).length+31) m.size ∧ Published n.heap root owner dir count (e::xs) ∧
      n.reg 0=report ∧ n.reg 2=.ptr pivot ∧ n.reg 12=.ptr root ∧
      n.heap.keys=m.heap.keys\retired (e::xs) ∧
      (∀ i∉root::owner::(e::xs).flatMap Binding.rows,n.heap.lookup i=m.heap.lookup i) ∧
      (∀ f,f≠0 → FingerTree.Code.read n.heap root f=FingerTree.Code.read m.heap root f) ∧
      (∀ i∈(e::xs).map Binding.parent,∀ f,f≠3 → f≠5 → FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f) ∧
      ∀ i f,f=0 ∨ f=1 → i≠root → i≠owner → i∉retired (e::xs) →
        FingerTree.Code.read n.heap i f=FingerTree.Code.read m.heap i f := by
  obtain ⟨p,lp,hdr⟩ := fetch header
  obtain ⟨l,ll,hand⟩ := fetch ready.1.locator
  obtain ⟨entry,li,atDir⟩ := fetch locator
  obtain ⟨rootRow,lr,count_⟩ := fetch size
  obtain ⟨ownerRow,lo⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
  have pkt := by simpa [FingerTree.Code.read,lr] using held
  have old := by simpa [FingerTree.Code.read,lr] using saved
  let newRoot := Function.update rootRow 0 (.ptr dir)
  let newOwner := Function.update (Function.update ownerRow 1 (.ptr e.leaf)) 2 (.scalar count)
  let h := (m.heap.insert root newRoot).insert owner newOwner
  let u : Mem := ⟨(((((((m.put 13 (.ptr root)).put 9 (.ptr e.handle)).put 9 (.ptr dir)).put 8 (.scalar count)).put 3 .nil).put 1 .nil).put 14 (.ptr owner)).reg,h⟩
  have init : begin_.exec m=some u := by
    simp [begin_,ops,Script.exec,Atom.exec,Assignment.eval,parent,leaf,own,lp,ll,li,lr,lo,hdr,hand,atDir,count_,
      Finmap.lookup_insert_of_ne,ne,Ne.symm ne,Finmap.insert_insert,u,h,newRoot,newOwner,Store.put,Function.update]
  have unchanged (i : ℕ) (nr : i≠root) (no : i≠owner) : h.lookup i=m.heap.lookup i := by simp [h,Finmap.lookup_insert_of_ne,nr,no]
  have active := ready.copy (k:=h) fun i member => unchanged i (fun eq => parentOutside (eq ▸ member)) (fun eq => ownerOutside (eq ▸ member))
  obtain ⟨k,run,settled,last_,owner_,_,root_,frame,space,parentFields,coords⟩ := loop_runs u (e::xs) owner .nil active distinct leaf parent
    (by simp [u,Store.put,Function.update]) (by simp [u,Store.put,Function.update]) own (by simp [u,Store.put])
  have rootSet : k.heap.lookup root=some newRoot := (frame _ parentOutside).trans (by simp [u,h,Finmap.lookup_insert_of_ne,ne])
  have ownerSet : k.heap.lookup owner=some newOwner := (frame _ ownerOutside).trans (by simp [u,h])
  have where_ : k.reg 13=.ptr root := root_.trans (by simp [u,Store.put,Function.update])
  let finalOwner := Function.update newOwner 8 (last .nil (e::xs))
  let z := k.heap.insert owner finalOwner
  let n : Mem := ⟨(((k.put 0 report).put 2 (.ptr pivot)).put 12 (.ptr root)).reg,z⟩
  have ret : finish.exec k=some n := by
    simp [finish,ops,Script.exec,Atom.exec,Assignment.eval,where_,owner_,last_,ownerSet,rootSet,Finmap.lookup_insert_of_ne,ne,
      newRoot,Function.update,pkt,old,n,z,finalOwner,Store.put]
  have newKeys : h.keys=m.heap.keys := by
    have rr : root∈m.heap.keys := Finmap.mem_of_lookup_eq_some lr
    simp only [h,insertKeys,Finset.insert_eq_of_mem rr,Finset.insert_eq_of_mem live]
  have sizeU : u.size=m.size := congrArg Finset.card newKeys
  have keysZ : z.keys=k.heap.keys := (insertKeys ..).trans (Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some ownerSet))
  have zRoot : z.lookup root=some newRoot := (Finmap.lookup_insert_of_ne _ ne).trans rootSet
  have zOwner : z.lookup owner=some finalOwner := Finmap.lookup_insert ..
  have each : AfterList z owner .nil (e::xs) := settled.copy fun i hi => Finmap.lookup_insert_of_ne _ (fun eq => ownerOutside (eq ▸ hi))
  have published : Published z root owner dir count (e::xs) := by
    refine ⟨?_,?_,?_,?_,each⟩ <;> simp [FingerTree.Code.read,zRoot,zOwner,newRoot,newOwner,finalOwner,headOf,ptr,Function.update]
  have whole := Routine.seq_runs 0 (begin_.sound 0 init).1 (Routine.seq_runs 0 run (finish.sound 0 ret).1)
  refine ⟨n,whole.mono ?_ ?_,published,by simp [n,Store.put,Function.update],by simp [n,Store.put,Function.update],by simp [n,Store.put],
    keysZ.trans (space.trans (congrArg (·\retired (e::xs)) newKeys)),?_,?rootFields,?permanent,?_⟩
  case rootFields =>
    intro f ne
    change FingerTree.Code.read z root f=_
    simp [FingerTree.Code.read,zRoot,lr,newRoot,Function.update_of_ne ne]
  case permanent =>
    intro i hi f h3 h5
    obtain ⟨q,hq,addr⟩ := List.mem_map.mp hi
    have mem : i∈(e::xs).flatMap Binding.rows := addr ▸ List.mem_flatMap.mpr ⟨q,hq,by simp [Binding.rows]⟩
    have nr : i≠root := fun eq => parentOutside (eq ▸ mem)
    have no : i≠owner := fun eq => ownerOutside (eq ▸ mem)
    change FingerTree.Code.read z i f=_
    rw [show FingerTree.Code.read z i f=FingerTree.Code.read k.heap i f from by simp [z,FingerTree.Code.read,Finmap.lookup_insert_of_ne,no],parentFields i hi f h3 h5]
    simp [u,FingerTree.Code.read,unchanged i nr no]
  · change 20+1+(40*(e::xs).length+1+1+8)≤_;omega
  · have sz := run.output_size
    change max m.size (max u.size k.size)≤m.size;omega
  · intro i missing
    simp only [List.mem_cons,not_or] at missing
    exact (Finmap.lookup_insert_of_ne _ missing.2.1).trans ((frame i missing.2.2).trans (unchanged i missing.1 missing.2.1))
  · intro i f field nr no alive
    have readK := coords i f field alive
    change FingerTree.Code.read z i f=_
    rw [show FingerTree.Code.read z i f=FingerTree.Code.read k.heap i f from by simp [z,FingerTree.Code.read,Finmap.lookup_insert_of_ne,no],readK]
    simp [u,FingerTree.Code.read,unchanged i nr no]

end DCH.JoinDelete.Physical.ExtractorInstall
