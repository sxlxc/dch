module

public import DCH.Unified.Merger.DirectLinks.Index
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Start
open PerturbBridge PhysMergerImpl.Bypass
open MergerReplace.Search (bank)

def Published (d : Directory) (dir : ℕ) (I : Inputs) (loc : LocatorTable) (h : Rows 10) :=
  ∃ band base root x l r xs ys, CertifiedBands d band I loc base ∧ Opened I root base x ∧
    (∃ link, x.lookup root = some link ∧ link 0 = .ptr band) ∧
    Bypass.Paired l (west I) xs ∧ Bypass.Paired r (east I) ys ∧
    r.Disjoint (l ∪ x) ∧ l.Disjoint x ∧ dir ∉ r ∪ (l ∪ x) ∧
    h = (r ∪ (l ∪ x)).insert dir (header root xs ys)

theorem publish_open {s : State} {d : Directory} {I : Inputs} {loc : LocatorTable}
    {root phi : ℕ} {x l r f : Rows 10} {xs ys : List ℕ}
    (rep : IndexRep d root I loc phi x) (stored : DirStored10 d f I.points)
    {band : ℕ} {link : Row} (rd : x.lookup root = some link) (hd : link 0 = .ptr band)
    (incoming : Wire.Attached x band I loc)
    (heap : s.heap = r ∪ (l ∪ (x ∪ f))) (rx : r.Disjoint (l ∪ (x ∪ f)))
    (lx : l.Disjoint (x ∪ f)) (df : x.Disjoint f)
    (a : Paired l (west I) xs) (b : Paired r (east I) ys) (ptr : s.reg 9 = .ptr root)
    (left : s.reg (bank false 3) = Search.front xs) (right : s.reg (bank true 3) = Search.front ys) :
    ∃ t owned dir, (Search.publish.toRoutine 8).Runs s t 9 (s.size+1) ∧
      t.heap = owned ∪ f ∧ owned.Disjoint f ∧ t.reg 9 = .ptr dir ∧ t.reg 0 = s.reg 0 ∧
      Seed.Contains (x ∪ f) t.heap ∧ PhysRep d dir I loc phi owned ∧ r.Disjoint (l ∪ x) ∧
      l.Disjoint x ∧ dir ∉ r ∪ (l ∪ x) ∧ owned = (r ∪ (l ∪ x)).insert dir (header root xs ys) := by
  let i := s.heap.keys.sup Nat.succ
  let row := header root xs ys
  let owned := (r ∪ (l ∪ x)).insert i row
  let t : State := ⟨((s.put 10 (.ptr i)).put 9 (.ptr i)).reg,s.heap.insert i row⟩
  have ev : Search.publish.exec s = some t := by
    simp +decide [Search.publish,Step.seqList,Step.exec,t,i,row,header,CertRefine.directoryRow,
      Store.put,ptr,left,right]
  have fresh : i ∉ s.heap := fresh_notMem_heap _
  have inc : Seed.Contains (x ∪ f) t.heap := by
    intro j v lk
    have more : s.heap.lookup j = some v := heap ▸ under rx (under lx lk)
    have ne : j ≠ i := fun e => fresh (e ▸ Finmap.mem_iff.mpr ⟨_,more⟩)
    exact (Finmap.lookup_insert_of_ne _ ne).trans more
  rw [← rows_union_assoc l x,← rows_union_assoc] at heap
  rw [← rows_union_assoc l x,rows_disjoint_union_right] at rx
  rw [rows_disjoint_union_right] at lx
  rw [heap,Finmap.mem_union,not_or] at fresh
  have dis : owned.Disjoint f := rows_disjoint_insert_left (rows_disjoint_union_left.mpr
    ⟨rx.2,rows_disjoint_union_left.mpr ⟨lx.2,df⟩⟩) fresh.2
  have sub : Seed.Contains x owned := by
    intro j v lk
    have l := under rx.1 (under lx.1 lk)
    have ne : j ≠ i := fun e => fresh.1 (e ▸ Finmap.mem_iff.mpr ⟨_,l⟩)
    exact (Finmap.lookup_insert_of_ne _ ne).trans l
  refine ⟨t,owned,i,(Step.sound _ _ ev).1,?_,dis,by simp [t,Store.put],
    by simp +decide [t,Store.put],inc,⟨⟨root,x,l,r,xs,ys,rep,a,b,rx.1,lx.1,fresh.1,rfl⟩,?_,
      ⟨row,link,band,root,Finmap.lookup_insert _,by simp [row,header,CertRefine.directoryRow],
        sub _ _ rd,hd,incoming.mono sub⟩⟩,rx.1,lx.1,fresh.1,rfl⟩
  · change s.heap.insert i row = _
    rw [heap,Finmap.insert_union]
  intro q m k
  obtain ⟨_,lk,_⟩ := stored.1 _ m
  exact dis _ (Finmap.mem_keys.mp k) (Finmap.mem_of_lookup_eq_some lk)

theorem attach_open {d : Directory} {band : ℕ} {I : Inputs} {loc : LocatorTable}
    {base frame : Rows 10} (s : State) (b : CertifiedBands d band I loc base)
    (legal : I.Legal) (heap : s.heap = base ∪ frame) (sep : base.Disjoint frame)
    (stored : DirStored10 d frame I.points) (ptr : s.reg 9 = .ptr band) :
    ∃ t owned dir phi work,
      attachRoutine.Runs s t work (C*(1+I.left.length+I.right.length)+frame.keys.card) ∧
      t.heap = owned ∪ frame ∧ owned.Disjoint frame ∧
      t.reg 9 = .ptr dir ∧ t.reg 0 = s.reg 0 ∧ Seed.Contains frame t.heap ∧
      PhysRep d dir I loc phi owned ∧ Published d dir I loc owned ∧
      work + phi ≤ C*(1+I.left.length+I.right.length) := by
  obtain ⟨w,g,wire,hw,dg,_,bands,path,top',keep'⟩ := Wire.runs b heap sep ptr
  obtain ⟨u,x,root,phi,k,go,hu,df,dir,first,_,⟨link,rd,hd,sub⟩,rep,opened,cost⟩ :=
    index_open w bands legal hw dg stored top'
  obtain ⟨v,l,r,xs,ys,scan,hv,rx,lx,a,c,top,keep,left,right⟩ := Bypass.both_runs rep hu dir
  rw [hu] at hv rx lx
  obtain ⟨t,owned,i,run,out,dis,root',save,more,ready,evidence⟩ :=
    publish_open rep stored rd hd (path.mono sub) hv rx lx df a c top left right
  have sz := go.output_size
  have start : s.size ≤ C*(1+I.left.length+I.right.length)+frame.keys.card := by
    rw [Store.size,heap,rows_union_card sep]
    exact Nat.add_le_add_right (b.size.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))) _
  have le := scan.output_size
  have eq : C*(1+I.left.length+I.right.length) =
      treeCap*(1+I.left.length+I.right.length)+1024*(1+I.left.length+I.right.length) :=
    Nat.add_mul _ _ _
  refine ⟨t,owned,i,phi,_,(Routine.seq_runs 8 wire (Routine.seq_runs 8 go (Routine.seq_runs 8 scan run))).mono le_rfl
    (by omega),out,dis,root',save.trans (keep.trans (first.trans keep')),fun _ _ lk => more _ _ (under df lk),
    ready,⟨band,g,root,x,l,r,xs,ys,bands,opened,⟨link,rd,hd⟩,a,c,evidence⟩,by omega⟩



end Start

end DCH.Unified.Merger.DirectLinks
