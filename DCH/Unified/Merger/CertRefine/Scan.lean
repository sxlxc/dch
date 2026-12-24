module

public import DCH.Unified.Merger.CertRefine.ScanSafety
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical
open DCH.JoinDelete.Physical (Directory)
open DCH.Unified.JoinDelete ScanSafety
open scoped Classical

abbrev project (h : Rows 10) : Rows 9 := Barrier.projectN (F:=9) 1 h

def staticMergeRoutine : Program := (RecordFields.routine core 1).bank 6

def Changed (a b : Rows 10) : Prop :=
  b.keys = a.keys ∧ ∀ i r, a.lookup i = some r →
    ∃ r', b.lookup i = some r' ∧
      (∀ j : Fin 10, j ≠ 5 → j ≠ 6 → r' j = r j) ∧
      Ref a.keys (r' 5) ∧ Ref a.keys (r' 6)

theorem chain_project {d : Directory} {h : Rows 10} {U : Finset Point}
    {xs : List Cell} (dir : DirStored10 d h U) (base : Based d xs)
    (sub : ∀ c ∈ xs, c.point ∈ U) (src : Copy.Source h (.report 1) xs) :
    Chain (project h) 1 xs := by
  induction xs with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨⟨r,rd,b,n⟩,_,tail⟩ := src
    obtain ⟨u,lk,x,y⟩ := dir.1 _ (sub c List.mem_cons_self)
    rw [← base _ List.mem_cons_self] at lk
    refine ⟨Barrier.projectRow (F:=9) 1 r,by simp [project,rd],b,n,
      ⟨Barrier.projectRow (F:=9) 1 u,by simp [project,lk],x,y⟩,
      ih (fun q m => base _ (.tail _ m)) (fun q m => sub _ (.tail _ m)) tail⟩

theorem chain_unproject {h : Rows 10} {xs : List Cell} (src : Chain (project h) 5 xs) :
    Copy.Source h (.report 5) xs := by
  induction xs with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨r,rd,b,n,_,tail⟩ := src
    rw [project,Barrier.projectN_lookup,Option.map_eq_some_iff] at rd
    obtain ⟨u,lk,rfl⟩ := rd
    exact ⟨⟨u,lk,b,n⟩,trivial,ih tail⟩

private theorem partition {a h frame : Rows 10} (keys : h.keys = (a ∪ frame).keys)
    (dis : a.Disjoint frame) (keep : ∀ i, i ∉ a.keys → h.lookup i = frame.lookup i) :
    ∃ b : Rows 10, b.keys = a.keys ∧ h = b ∪ frame ∧ b.Disjoint frame := by
  have sub : a.keys ⊆ h.keys := by rw [keys,Finmap.keys_union]; exact Finset.subset_union_left
  let b : Rows 10 := Finmap.keysLookupEquiv.symm
    ⟨⟨a.keys,fun i => if i ∈ a.keys then h.lookup i else none⟩,fun i => by
      by_cases m : i ∈ a.keys
      · simp [m,Finmap.lookup_isSome,Finmap.mem_keys.mp (sub m)]
      · simp [m]⟩
  have bk : b.keys = a.keys := by simp [b]
  refine ⟨b,bk,?_,by rwa [rows_disjoint_iff_keys,bk,← rows_disjoint_iff_keys]⟩
  apply Finmap.ext_lookup
  intro i
  by_cases m : i ∈ a.keys
  · rw [Finmap.lookup_union_left (show i ∈ b by rwa [← Finmap.mem_keys,bk])]
    simp [b,m]
  · rw [Finmap.lookup_union_right (show i ∉ b by rwa [← Finmap.mem_keys,bk]),keep i m]

private theorem widened {s : Mem} {n : FingerTree.Code.Memory} {work : ℕ}
    (run : core.Runs ⟨(s.base (R:=10) (K:=6)).reg,project s.heap⟩ ⟨n.regs,n.heap⟩ work s.size) :
    ∃ t, staticMergeRoutine.Runs s t work s.size ∧ t.reg 1 = n.regs 1 ∧
      t.heap = RecordFields.heap (Barrier.extraN (F:=9) 1 s.heap) n.heap ∧
      ∀ i : Fin 16, 10 ≤ i.val → t.reg i = s.reg i := by
  have high := stable.runs (Barrier.extraN (F:=9) 1 s.heap) run
  have eq : RecordFields.store (Barrier.extraN (F:=9) 1 s.heap)
      (⟨(s.base (R:=10) (K:=6)).reg,project s.heap⟩ : Store 10 9) =
        s.base (R:=10) (K:=6) := by
    simp [RecordFields.store,project,Barrier.heap_projectN,Store.base]
  rw [eq] at high
  have bank := Routine.bank_runs _ (s.extra (R:=10) (K:=6)) high
  rw [Store.extend_base] at bank
  refine ⟨_,bank,?_,rfl,?_⟩
  · exact Fin.addCases_left (motive:=fun _ => Word) (left:=n.regs)
      (right:=s.extra (R:=10) (K:=6)) 1
  · intro i hi
    let j : Fin 6 := ⟨i.val-10,by omega⟩
    have e : i = Fin.natAdd 10 j := Fin.ext (by simp [j];omega)
    rw [e]
    exact Fin.addCases_right (motive:=fun _ => Word) (left:=n.regs)
      (right:=s.extra (R:=10) (K:=6)) j

theorem staticMergeRoutine_runs (s : Mem) (a frame : Rows 10) (A B : List Cell)
    (heap : s.heap = a ∪ frame) (dis : a.Disjoint frame)
    (ha : Chain (project s.heap) 1 A) (hb : Chain (project s.heap) 1 B)
    (cur : s.reg 0 = head A) (other : s.reg 1 = head B)
    (acc : s.reg 2 = .nil) (nil : s.reg 3 = .nil)
    (distinct : MergeMachine.Unique (A ++ B))
    (ordA : (A.map Cell.point).Pairwise (fun p q => p.1 ≤ q.1))
    (ordB : (B.map Cell.point).Pairwise (fun p q => p.1 ≤ q.1))
    (inside : ∀ c ∈ A ++ B, c.addr ∈ a.keys)
    (links : Links a.keys (project s.heap)) :
    ∃ t b out, staticMergeRoutine.Runs s t (60*(A.length+B.length)+12) s.size ∧
      t.heap = b ∪ frame ∧ b.Disjoint frame ∧ Changed a b ∧
      Copy.Source t.heap (.report 5) out ∧ t.reg 1 = head out ∧ out ⊆ A ++ B ∧
      out.map Cell.point = UpperChain ((A.map Cell.point).toFinset ∪ (B.map Cell.point).toFinset) ∧
      ∀ i : Fin 16, 10 ≤ i.val → t.reg i = s.reg i := by
  let m : FingerTree.Code.Memory := ⟨(s.base (R:=10) (K:=6)).reg,project s.heap⟩
  obtain ⟨n,out,tr,keys,_,_,chain,top,sub,hull,fields,away⟩ :=
    UnionScan.run_local A B m ha hb cur other acc nil distinct ordA ordB
  have run : core.Runs ⟨m.regs,m.heap⟩ ⟨n.regs,n.heap⟩ (60*(A.length+B.length)+12) s.size := by
    have sz : s.size = m.heap.keys.card := by simp [Store.size,m,project]
    rw [sz]
    refine ⟨(UnionScan.final_ n).pc,?_,tr⟩
    change FingerTree.Code.Link.thenCode _ _ _ (FingerTree.Code.Link.right _
      (FingerTree.Code.Flow.entry ScanMachine.blocks 9)) = _
    rw [FingerTree.Code.Link.right_code]
    have last := FingerTree.Code.Flow.halt ScanMachine.blocks (b:=9) rfl rfl n
    change UnionScan.scanCode (FingerTree.Code.Flow.entry ScanMachine.blocks 9) = .halt at last
    rw [last]; rfl
  have hregs : Regs a.keys m.regs := by
    intro i hi
    have one {xs : List Cell} (inc : xs ⊆ A ++ B) : Ref a.keys (head xs) := by
      intro j hj
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (head_mem hj)
      exact inside c (inc hc)
    fin_cases i <;> try contradiction
    · change Ref a.keys (s.reg 0); rw [cur]; exact one (List.subset_append_left ..)
    · change Ref a.keys (s.reg 1); rw [other]; exact one (List.subset_append_right ..)
    · change Ref a.keys (s.reg 2); simp [acc,Ref]
    · change Ref a.keys (s.reg 3); simp [nil,Ref]
  have safe : Links a.keys n.heap := preserve run hregs links
  obtain ⟨t,go,reg,ht,keep⟩ := widened (n:=n) run
  have proj : project t.heap = n.heap := by rw [ht,project,Barrier.projectN_heap]
  have old : RecordFields.heap (Barrier.extraN (F:=9) 1 s.heap) m.heap = s.heap :=
    Barrier.heap_projectN ..
  have kt : t.heap.keys = (a ∪ frame).keys := by
    rw [ht,RecordFields.keys,keys]; simp [m,project,heap]
  have fixed (i) (hi : i ∉ a.keys) : t.heap.lookup i = frame.lookup i := by
    have no : i ∉ (A ++ B).map Cell.addr := by
      intro mem
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
      exact hi (inside _ hc)
    rw [ht,RecordFields.lookup,away i no,← RecordFields.lookup,old,heap,
      Finmap.lookup_union_right (fun h => hi (Finmap.mem_keys.mpr h))]
  obtain ⟨b,bk,tb,bd⟩ := partition kt dis fixed
  refine ⟨t,b,out,go,tb,bd,⟨bk,?_⟩,chain_unproject (proj.symm ▸ chain),
    reg.trans top,sub,hull,keep⟩
  intro i r rd
  have mem := Finmap.mem_of_lookup_eq_some rd
  have mb : i ∈ b := Finmap.mem_keys.mp (bk.symm ▸ mem)
  obtain ⟨q,l⟩ := Finmap.mem_iff.mp mb
  have oldi : s.heap.lookup i = some r := by rw [heap,Finmap.lookup_union_left (Finmap.mem_keys.mp mem),rd]
  have newi : t.heap.lookup i = some q := by rw [tb,Finmap.lookup_union_left mb,l]
  have rn : n.heap.lookup i = some (Barrier.projectRow (F:=9) 1 q) := by
    rw [← proj]; simp [project,newi]
  have rm : m.heap.lookup i = some (Barrier.projectRow (F:=9) 1 r) := by
    simp [m,project,oldi]
  refine ⟨q,l,?_,safe i mem _ rn 5 (.inr (.inl rfl)),safe i mem _ rn 6 (.inr (.inr rfl))⟩
  intro j j5 j6
  refine Fin.addCases (m:=9) (n:=1) (motive:=fun j : Fin 10 =>
    j ≠ 5 → j ≠ 6 → q j = r j) (fun f h5 h6 => ?_) (fun f _ _ => ?_) j j5 j6
  · have eq := fields i f (fun h => h5 (h ▸ rfl)) (fun h => h6 (h ▸ rfl))
    simp only [FingerTree.Code.read,rn,rm,Option.map_some,Option.some.injEq] at eq
    exact eq
  · rw [ht,RecordFields.lookup,rn,Option.map_some,Option.some.injEq] at newi
    rw [← newi,RecordFields.last]
    simp [Barrier.extraN,oldi,Barrier.extraRow]

end DCH.Unified.Merger.CertRefine
