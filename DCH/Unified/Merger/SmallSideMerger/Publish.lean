module

public import DCH.Unified.Merger.SmallSideMerger.Normalize
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SmallSideMerger
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine
open FingerTree24Mut (Step)
open scoped Classical


def install : Step 16 10 := .seqList [
  .alloc 9,.write 9 0 0,.write 9 1 1,.write 9 2 2,.write 9 3 3,.write 9 4 4,
  .write 9 5 5,.write 9 6 6,.write 9 7 7,.const 1 8,.write 9 9 8,.copy 2 0]

variable {s : Mem} {d : Directory} {I : Inputs} {xs ys vs : List Cell}
    {h frame : Rows 10} {side : Bool}

theorem install_runs (heap : s.heap = h ∪ frame) (dis : h.Disjoint frame)
    (partner : s.reg 0 = head xs) (short : s.reg 1 = head ys)
    (hull : s.reg 2 = head vs) (flag : s.reg 3 = bit side) (last : s.reg 4 = lastPtr xs)
    (found : Found s (fingers ys xs)) :
    ∃ t i, (install.toRoutine 8).Runs s t 23 (s.size+1) ∧
      t.heap = h.insert i (header side xs ys vs) ∪ frame ∧ i ∉ h ∧
      (h.insert i (header side xs ys vs)).Disjoint frame ∧
      t.reg 9 = .ptr i ∧ t.reg 0 = head vs ∧ t.reg 11 = s.reg 11 := by
  let i := s.heap.keys.sup Nat.succ
  let t : Mem := ⟨(((s.put 9 (.ptr i)).put 8 (.scalar 1)).put 0 (head vs)).reg,
    s.heap.insert i (header side xs ys vs)⟩
  obtain ⟨l,r,w⟩ := found
  have ev : install.exec s = some t := by
    simp +decide [install,Step.seqList,Step.exec,Store.put,t,header,i,partner,short,
      hull,flag,last,l,r,w]
  have no : i ∉ s.heap := fresh_notMem_heap _
  rw [heap,Finmap.mem_union,not_or] at no
  refine ⟨t,i,(Step.sound _ _ ev).1,?_,no.1,rows_disjoint_insert_left dis no.2,
    by simp +decide [t,Store.put],by simp +decide [t,Store.put]⟩
  change s.heap.insert i _ = _
  rw [heap,rows_insert_union no.2]

def publishSmall : CertRefine.Program := .seq 8 search (install.toRoutine 8)

structure Published (d : Directory) (I : Inputs) (vs : List Cell) (frame : Rows 10)
    (t : Mem) (i : ℕ) (owned : Rows 10) : Prop where
  heap : t.heap = owned ∪ frame
  dis : owned.Disjoint frame
  root : t.reg 9 = .ptr i
  rep : SmallRep d i I (table vs) owned
  cur : t.reg 0 = head vs
  src : Copy.Source t.heap (.report 5) vs
  based : Based d vs
  order : vs.map Cell.point = I.visible
  back : Back t.heap 4 .nil vs

theorem back_extend {i : ℕ} {r : Row} {w : Word} (free : i ∉ h) (b : Back h 4 w vs) :
    Back (h.insert i r ∪ frame) 4 w vs := by
  induction vs generalizing w with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨⟨v,l,e⟩,tl⟩ := b
    have m : c.addr ∈ h := Finmap.mem_iff.mpr ⟨_,l⟩
    refine ⟨⟨v,?_,e⟩,ih tl⟩
    rw [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr m)),
      Finmap.lookup_insert_of_ne _ (show c.addr ≠ i from fun eq => free (eq ▸ m)),l]

theorem publishSmall_runs (legal : I.Legal) (dir : DirStored10 d frame I.points)
    (heap : s.heap = h ∪ frame) (dis : h.Disjoint frame) (o : Oriented I side xs ys)
    (g : Graph d I xs ys vs h) (a : Back h 3 .nil xs) (b : Back h 4 .nil vs)
    (p : Ports s side xs ys vs) (last : s.reg 4 = lastPtr xs) :
    ∃ t i owned, publishSmall.Runs s t (22*xs.length+44) (s.size+1) ∧
      Published d I vs frame t i owned ∧ t.reg 11 = s.reg 11 ∧
        ∀ us, us ⊆ xs ++ ys → us.map Cell.point = I.visible → SmallRep d i I (table us) owned := by
  have reads (c) (m : c ∈ xs ++ ys) : Readable s.heap c := by
    obtain ⟨v,lk,x,_⟩ := dir.1 _ (o.mem c m)
    exact ⟨v,by rw [heap,g.based c m];exact under dis lk,x⟩
  obtain ⟨u,run,eq,found,keep⟩ := search_runs
    (by rw [heap]; exact lift_source g.first) (by rw [heap];exact lift_source g.second)
    reads p.partner p.short
  obtain ⟨t,i,go,out,free,sep,ptr,top,keepLast⟩ :=
    install_runs (eq.trans heap) dis ((keep 0 (by decide)).trans p.partner)
      ((keep 1 (by decide)).trans p.short) ((keep 2 (by decide)).trans p.hull)
      ((keep 3 (by decide)).trans p.flag) ((keep 4 (by decide)).trans last) found
  let owned := h.insert i (header side xs ys vs)
  have rep : SmallRep d i I (table vs) owned := by
    refine ⟨legal,⟨side,xs,ys,vs,h,o,g,a,b,free,rfl,vs,g.subset,g.order,rfl⟩,?_,dir.2⟩
    intro q mq k
    obtain ⟨_,l,_⟩ := dir.1 q mq
    exact sep _ (Finmap.mem_keys.mp k) (Finmap.mem_iff.mpr ⟨_,l⟩)
  have su := run.output_size
  refine ⟨t,i,owned,(Routine.seq_runs 8 run go).mono (by omega) (by omega),
    ⟨out,sep,ptr,rep,top,?_,fun _ m => g.based _ (g.subset m),g.order,?_⟩,
    keepLast.trans (keep 11 (by decide)),fun us sub order =>
      ⟨legal,⟨side,xs,ys,vs,h,o,g,a,b,free,rfl,us,sub,order,rfl⟩,rep.bases⟩⟩
  · apply reportSource_mono g.hull
    intro c m
    have live := Finmap.mem_keys.mp (source_live g.hull m)
    rw [out,Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr live)),
      Finmap.lookup_insert_of_ne _ (fun (e : c.addr = i) => free (e ▸ live))]
  rw [out]
  exact back_extend free b

end DCH.Unified.Merger.SmallSideMerger
