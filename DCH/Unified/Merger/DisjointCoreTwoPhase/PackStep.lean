module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.PackWrite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Split)
open FingerTree24Mut (Step)
open scoped Classical
open DCH.Unified.JoinDelete
namespace Fusion

variable {s : State} {j : Job} {z : SiteData} {v : Splitter.ClosedTree.Regs}
    {p w : Word} {n i : ℕ}

/-- Release before allocating. The allocator may reuse the old address.
The second header owns all six span fields until fetchB releases it. -/
theorem allocateSpan_runs (a : Gathered s j i n) (mem : n ∈ s.heap) :
    ∃ t k, allocateSpan.Runs s t 3 s.size ∧ k ∉ s.heap.erase n ∧
      t.heap = (s.heap.erase n).insert k (fun _ => .nil) ∧
      Gathered t j i k ∧ saved t = saved s ∧ t.size = s.size := by
  let u : State := ⟨s.reg,s.heap.erase n⟩
  let k := u.heap.keys.sup Nat.succ
  let t : State := ⟨(s.put (port 1) (.ptr k)).reg,u.heap.insert k (fun _ => .nil)⟩
  have ev : (Step.free (port 1)).exec s = some u := by simp [Step.exec,a.header,mem,u]
  have one : ((Step.free (port 1)).toRoutine (port 27)).Runs s u 1 s.size := (Step.sound _ _ ev).1
  have two : ((Step.alloc (port 1)).toRoutine (port 27)).Runs u t 1 (u.size+1) :=
    (Step.sound _ _ rfl).1
  have room : u.size + 1 = s.size := keys_erase_card_of_mem (Finmap.mem_keys.mpr mem)
  have fresh : k ∉ u.heap := FingerTree24Mut.fresh_notMem_heap _
  have keep : saved t = saved s := by funext x;exact Function.update_of_ne (apart x 1) ..
  refine ⟨t,k,(Routine.seq_runs (port 27) one two).mono le_rfl (by omega),fresh,rfl,?_,keep,?_⟩
  · refine ⟨?_,?_,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · obtain ⟨l,r,fr,st,x,y⟩ := a.toReversePorts
      constructor <;> rw [keep] <;> assumption
    all_goals simp +decide [t,Store.put,a.site,a.root,a.left,a.right,a.root',a.left',a.right',a.packet,a.zero]
  exact (keys_insert_card_of_notMem _ (by rwa [Finmap.mem_keys] : k ∉ u.heap.keys)).trans room

theorem packJoined_runs (cur : saved s (arg 3) = .ptr z.addr)
    (lk : s.heap.lookup z.addr = some (siteRow z p w)) (handle : z.handle = .ptr n)
    (hdr : s.heap.lookup n = some (SplitterFast.snap v true)) (diff : n ≠ z.addr)
    (fields : PackedFields j v) (args : ReversePorts s j) (lo : z.lo = j.lo) (hi : z.hi = j.hi) :
    ∃ t k, packJoined.Runs s t 63 s.size ∧ k ∉ s.heap.erase n ∧
      t.heap = ((s.heap.erase n).insert z.addr (j.a k)).insert k (j.b (saved s (cell 25))) ∧
      saved t (cell 25) = .ptr z.addr ∧ saved t (arg 3) = w ∧
      (∀ x, x ≠ arg 3 → x ≠ cell 25 → saved t x = saved s x) ∧ t.size = s.size := by
  obtain ⟨u,one,hp,data,tail,old,keep⟩ := gather_runs cur lk handle hdr fields args
  obtain ⟨a,k,alloc,off,heap,load,bank,sz⟩ :=
    allocateSpan_runs data (hp.symm ▸ Finmap.mem_of_lookup_eq_some hdr)
  rw [hp] at off heap
  have row : (s.heap.erase n).lookup z.addr = some (siteRow z p w) :=
    (Finmap.lookup_erase_ne diff.symm).trans lk
  have ne : z.addr ≠ k := fun e => off (e ▸ Finmap.mem_of_lookup_eq_some row)
  let g := a.heap.insert z.addr (j.a k)
  let m : State := ⟨a.reg,g⟩
  have two := writeA_runs load (by rw [heap,Finmap.lookup_insert_of_ne _ ne];exact row) lo hi
  have more : Gathered m j z.addr k := by
    obtain ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_⟩ := load
    constructor
    · constructor <;> assumption
    all_goals assumption
  have live : m.heap.lookup k = some (fun _ => Word.nil) := by
    change g.lookup k = _
    unfold g
    rw [Finmap.lookup_insert_of_ne _ ne.symm,heap,Finmap.lookup_insert]
  have three := writeB_runs more live
  let t : State := ⟨(m.put (slot (cell 25)) (.ptr z.addr)).reg,g.insert k (j.b (saved a (cell 25)))⟩
  have result : t.heap = ((s.heap.erase n).insert z.addr (j.a k)).insert k (j.b (saved s (cell 25))) := by
    change (a.heap.insert _ _).insert _ _ = _
    rw [heap,bank,old,Finmap.insert_insert_of_ne _ ne.symm,Finmap.insert_insert]
  have mid : m.size ≤ a.size := two.output_size
  have go : packJoined.Runs s t 63 s.size :=
    (Routine.seq_runs (port 27) one (Routine.seq_runs (port 27) alloc
      (Routine.seq_runs (port 27) two three))).mono le_rfl (by have := one.output_size;omega)
  have save (x) (d : x ≠ cell 25) : saved t x = saved u x :=
    (Function.update_of_ne (slots_ne (fun e => d (Fin.ext e))) _ a.reg).trans (congrFun bank x)
  refine ⟨t,k,go,off,result,Function.update_self ..,(save _ (by decide)).trans tail,
    fun x b d => (save x d).trans (keep x b),?_⟩
  have ma := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some row)
  have mb := keys_erase_card_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hdr))
  rw [Store.size,Store.size,result,keys_insert_eq,keys_insert_eq,Finset.insert_eq_of_mem ma,
    Finset.card_insert_of_notMem (by rwa [Finmap.mem_keys])]
  exact mb

theorem rewrap {h f : Heap} {k : ℕ} (sp : Split s.heap ((h.insert n (SplitterFast.snap v true)).insert
    z.addr (siteRow z p w)) f) (diff : n ≠ z.addr) (old : n ∉ h) (fresh : k ∉ s.heap.erase n)
    (j : Job) (tail : Word) :
    Split (((s.heap.erase n).insert z.addr (j.a k)).insert k (j.b tail))
      ((h.insert z.addr (j.a k)).insert k (j.b tail)) f ∧ k ∉ h.insert z.addr (j.a k) := by
  rw [Finmap.insert_insert_of_ne _ diff] at sp
  have rm := sp.erase (i:=n) (Finmap.mem_insert.mpr (.inl rfl))
  rw [rows_erase_insert_of_notMem (fun m => (Finmap.mem_insert.mp m).elim diff old)] at rm
  obtain ⟨off,free⟩ := rm.fresh fresh
  have ins := rm.insert (rm.sep z.addr (Finmap.mem_insert.mpr (.inl rfl))) (j.a k)
  rw [Finmap.insert_insert] at ins
  exact ⟨ins.insert free _,by simpa only [Finmap.mem_insert] using off⟩

end Fusion
end DCH.Unified.Merger.DisjointCoreTwoPhase
