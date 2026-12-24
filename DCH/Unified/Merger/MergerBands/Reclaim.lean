module

public import DCH.Unified.Merger.CertRefine.Tape
public import DCH.Unified.Merger.CertRefine.Credit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

/-- Header slot and successor field. The padded chains precede both sets
of band, guard and shortcut lists. Slot nine links selections and coordinates. -/
abbrev Slot := Fin 10 × Fin 10
def slots : List Slot :=
  [(1,4),(2,4),(3,2),(4,3),(5,2),(6,2),(7,3),(8,2),(9,9)]

inductive Blocks (header : Row) : List Slot → Rows 10 → Prop
  | nil : Blocks header [] ∅
  | cons {i f rest a b ads} (sep : a.Disjoint b) (keys : a.keys = ads.toFinset)
      (nd : ads.Nodup) (path : Spine f a (header i) ads)
      (tail : Blocks header rest b) : Blocks header ((i,f)::rest) (a ∪ b)

def dropBlocks : List Slot → CertRefine.Program
  | [] => Routine.skip 16 10
  | (i,f)::rest => .seq 8 (rRead 9 i 0)
      (.seq 8 (freeSpine f 0 1 8) (dropBlocks rest))

theorem dropBlocks_runs {header : Row} {ls : List Slot} {a frame : Rows 10}
    {root : ℕ} (s : Mem) (inv : Blocks header ls a)
    (heap : s.heap = a ∪ frame) (sep : a.Disjoint frame)
    (ptr : s.reg 9 = .ptr root) (lk : frame.lookup root = some header) :
    ∃ t, (dropBlocks ls).Runs s t (7*a.keys.card + 6*ls.length) s.size ∧
      t.heap = frame ∧ t.reg 9 = .ptr root := by
  induction inv generalizing s with
  | nil =>
    exact ⟨s,(Routine.skip_runs s).mono (Nat.zero_le _) le_rfl,by simpa using heap,ptr⟩
  | @cons i f rest a b ads dis keys nd path _ ih =>
    obtain ⟨da,db⟩ := rows_disjoint_union_left.mp sep
    let u := s.put 0 (header i)
    have read : (rRead 9 i 0).Runs s u 1 s.size :=
      rRead_runs s 9 i 0 ptr (by rw [heap]; exact under sep lk)
    have eq : u.heap = a ∪ (b ∪ frame) := heap.trans (rows_union_assoc ..)
    have cut := rows_disjoint_union_right.mpr ⟨dis,da⟩
    obtain ⟨v,free,hv,_,_,keep⟩ := freeSpine_runs f 0 1 8
      (by decide) (by decide) (by decide) eq cut keys nd (by simpa [u,Store.put] using path)
    obtain ⟨t,go,out,root'⟩ := ih v hv db ((keep 9 (by decide) (by decide)
      (by decide)).trans (by simp [u,Store.put,ptr]))
    have sz : u.size = s.size := rfl
    have le := free.output_size
    refine ⟨t,(Routine.seq_runs 8 read (Routine.seq_runs 8 free go)).mono ?_ (by omega),out,root'⟩
    rw [rows_union_card dis,keys,List.toFinset_card_of_nodup nd,List.length_cons]
    omega

/-- The public root remains readable until the last list has been freed.
Its first field names the ordinary merger directory. -/
structure Layout (d : Directory) (root : ℕ) (I : Inputs) (loc : LocatorTable)
    (owned : Rows 10) : Prop where
  parts : ∃ core aux dir header, CoreRep d dir I loc core ∧
    header 0 = Word.ptr dir ∧ root ∉ core ∧ Blocks header slots aux ∧
    aux.Disjoint (core.insert root header) ∧ owned = aux ∪ core.insert root header

def detach : Step 16 10 := .seqList [.read 9 0 0,.free 9,.copy 0 9]

def reclaimBandsRoutine : CertRefine.Program :=
  .seq 8 (dropBlocks slots) (.seq 8 (detach.toRoutine 8) reclaimCoreRoutine)

theorem reclaimBandsRoutine_runs {d : Directory} {root : ℕ} {I : Inputs}
    {loc : LocatorTable} {owned frame : Rows 10} (s : Mem)
    (rep : Layout d root I loc owned) (heap : s.heap = owned ∪ frame)
    (sep : owned.Disjoint frame) (ptr : s.reg 9 = .ptr root) :
    ∃ t work, reclaimBandsRoutine.Runs s t work s.size ∧ t.heap = frame ∧
      work ≤ 64 * (1 + owned.keys.card) := by
  obtain ⟨core,aux,dir,h,cr,base,fresh,blocks,dis,rfl⟩ := rep.parts
  obtain ⟨da,dc⟩ := rows_disjoint_union_left.mp sep
  have mem : root ∈ core.insert root h := Finmap.mem_insert.mpr (.inl rfl)
  have lk : (core.insert root h ∪ frame).lookup root = some h :=
    (Finmap.lookup_union_left mem).trans (Finmap.lookup_insert _)
  obtain ⟨u,drop,hu,cur⟩ := dropBlocks_runs s blocks (heap.trans (rows_union_assoc ..))
    (rows_disjoint_union_right.mpr ⟨dis,da⟩) ptr lk
  have rd : u.heap.lookup root = some h := hu ▸ lk
  have live : root ∈ u.heap := Finmap.mem_iff.mpr ⟨_,rd⟩
  let v : Mem := ⟨((u.put 0 (.ptr dir)).put 9 (.ptr dir)).reg,u.heap.erase root⟩
  have ev : detach.exec u = some v := by
    simp +decide [detach,Step.seqList,Step.exec,cur,rd,base,live,v,Store.put]
  have pop : (detach.toRoutine 8).Runs u v 5 u.size := (Step.sound _ _ ev).1
  have hv : v.heap = core ∪ frame := by
    change u.heap.erase root = _
    rw [hu,rows_erase_union (dc _ mem)]
    congr 1
    apply Finmap.ext_lookup
    intro i
    by_cases e : i = root
    · subst i; simp [Finmap.lookup_eq_none.mpr fresh]
    rw [Finmap.lookup_erase_ne e,Finmap.lookup_insert_of_ne _ e]
  obtain ⟨t,k,go,out,cost⟩ := reclaimCoreRoutine_runs v cr hv
    (fun i m => dc i (Finmap.mem_insert.mpr (.inr m))) (by simp [v,Store.put])
  have a := drop.output_size
  have b := pop.output_size
  refine ⟨t,_,(Routine.seq_runs 8 drop (Routine.seq_runs 8 pop go)).mono le_rfl
    (by omega),out,?_⟩
  rw [rows_union_card dis,keys_insert_card_of_notMem _ (fun m => fresh (Finmap.mem_keys.mp m))]
  have len : slots.length = 9 := rfl
  omega

end DCH.Unified.Merger.MergerBands
