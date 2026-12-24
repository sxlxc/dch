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

namespace Gaps
open SymbolicCreate

/-- Fields 0 and 1 are ray exit columns, field 2 is the previous
selection in this band. The saved origin and the ownership link can
be stored independently. The machine traverses the records backwards. -/
inductive Selections (f : Rows 10) (lo : SymX) : Word → SymX → List SymGap → Prop
  | nil (hi) : Selections f lo .nil hi [⟨lo,hi⟩]
  | step {i r x y l h hi ds} (lk : f.lookup i = some r)
      (left : r 0 = .ptr l) (right : r 1 = .ptr h)
      (lx : SymXRow f l x) (hy : SymXRow f h y)
      (prev : Selections f lo (r 2) x ds) :
      Selections f lo (.ptr i) hi (ds ++ [⟨x,y⟩,⟨y,hi⟩])

/-- Band rows have two bounding gates, a previous-band pointer, and a
finger at the last selection. No gap cell is part of the input. -/
inductive Bands (f : Rows 10) : Word → List SymGap → Prop
  | nil : Bands f .nil []
  | step {i r lo hi l h ds es} (lk : f.lookup i = some r)
      (left : r 0 = .ptr l) (right : r 1 = .ptr h)
      (lx : SymXRow f l lo) (hy : SymXRow f h hi)
      (items : Selections f lo (r 3) hi ds) (prev : Bands f (r 2) es) :
      Bands f (.ptr i) (es ++ ds)

def column (f : Rows 10) (w : Word) (x : SymX) := ∃ i, w = .ptr i ∧ SymXRow f i x

structure Out (s : Mem) (f base : Rows 10) (ds : List SymGap) : Prop where
  inc : Seed.Contains base f
  nil : s.reg 8 = .nil
  rows : ∃ g ads, s.heap = g ∪ f ∧ g.Disjoint f ∧ g.keys = ads.toFinset ∧ ads.Nodup ∧
    ads.length = ds.length ∧ Spine 2 g (s.reg 1) ads ∧ GapCells base g ds ads

variable {s : Mem} {base : Rows 10} {f g : Rows 10} {ds : List SymGap} {ads : List ℕ}

theorem Out.read (a : Out s f base ds) : Seed.Contains f s.heap := by
  obtain ⟨g,_,heap,dis,_⟩ := a.rows
  rw [heap];exact fun _ _ => under dis

theorem Out.keep (a : Out s f base ds) {t : Mem} (heap : t.heap = s.heap)
    (one : t.reg 1 = s.reg 1) (nil : t.reg 8 = s.reg 8) : Out t f base ds := by
  obtain ⟨g,ads,h,sep,k,n,len,path,cells⟩ := a.rows
  exact ⟨a.inc,nil.trans a.nil,g,ads,heap.trans h,sep,k,n,len,one.symm ▸ path,cells⟩

theorem liftCells {f' g' : Rows 10} (a : GapCells f g ds ads)
    (inc : Seed.Contains f f') (more : Seed.Contains g g') : GapCells f' g' ds ads := by
  have point {i p} (h : TaggedPointRow f i p) : TaggedPointRow f' i p := by
    obtain ⟨r,l,z⟩ := h
    exact ⟨r,inc _ _ l,z⟩
  have col {i x} (h : SymXRow f i x) : SymXRow f' i x := by
    cases x with
    | point =>
      obtain ⟨r,j,l,a,b,c⟩ := h
      exact ⟨r,j,inc _ _ l,a,b,point c⟩
    | meet =>
      obtain ⟨r,j,k,l,m,rd,a,b,c,d,e,u,v,w,z⟩ := h
      exact ⟨r,j,k,l,m,inc _ _ rd,a,b,c,d,e,point u,point v,point w,point z⟩
  induction ds generalizing ads with
  | nil => cases ads <;> trivial
  | cons d ds ih =>
    cases ads with
    | nil => contradiction
    | cons i ads =>
      obtain ⟨⟨r,l,h,lk,x,y,n,a,b⟩,tail⟩ := a
      exact ⟨⟨r,l,h,more _ _ lk,x,y,n,col a,col b⟩,ih tail⟩

def push : Step 16 10 :=
  .seqList [.alloc 7,.write 7 0 5,.write 7 1 4,.write 7 2 1,.copy 7 1,.copy 5 4]

theorem push_runs {x y : SymX} (a : Out s f base ds) (lx : column base (s.reg 5) x)
    (hy : column base (s.reg 4) y) :
    ∃ t, (push.toRoutine 8).Runs s t 11 (s.size+1) ∧ Out t f base (⟨x,y⟩::ds) ∧
      t.reg 4 = s.reg 5 ∧ ∀ i : Fin 16, i ≠ 1 → i ≠ 4 → i ≠ 7 → t.reg i = s.reg i := by
  obtain ⟨g,ads,heap,sep,k,n,len,path,cells⟩ := a.rows
  let j := s.heap.keys.sup Nat.succ
  let r := directoryRow (s.reg 5) (s.reg 4) (s.reg 1)
  let t : Mem := ⟨(((s.put 7 (.ptr j)).put 1 (.ptr j)).put 4 (s.reg 5)).reg,s.heap.insert j r⟩
  have ev : push.exec s = some t := by
    simp +decide [push,Step.seqList,Step.exec,t,r,directoryRow,j,Store.put]
  have new : j ∉ s.heap := fresh_notMem_heap _
  rw [heap,Finmap.mem_union,not_or] at new
  have fresh : j ∉ ads := by rw [← List.mem_toFinset,← k];exact new.1
  have more : Seed.Contains g (g.insert j r) := fun i v l =>
    (Finmap.lookup_insert_of_ne _ (fun (e : i = j) => new.1 (e ▸ Finmap.mem_keys.mp
      (Finmap.mem_of_lookup_eq_some l)))).trans l
  refine ⟨t,(Step.sound _ _ ev).1,⟨a.inc,by simp +decide [t,Store.put,a.nil],
    g.insert j r,j::ads,?_,rows_disjoint_insert_left sep new.2,?_,List.nodup_cons.mpr ⟨fresh,n⟩,
    by simp [len],?_,?_⟩,by simp [t,Store.put],?_⟩
  · change s.heap.insert j r = _
    rw [heap,rows_insert_union new.2]
  · rw [keys_insert_eq,k,List.toFinset_cons]
  · refine ⟨by simp +decide [t,Store.put],r,Finmap.lookup_insert _,?_⟩
    rw [show r 2 = s.reg 1 by simp [r,directoryRow]]
    exact path.mono fun i m => Finmap.lookup_insert_of_ne _ (fun e => fresh (e ▸ m))
  · obtain ⟨l,u,p⟩ := lx
    obtain ⟨h,v,q⟩ := hy
    exact ⟨⟨r,l,h,Finmap.lookup_insert _,by simp [r,directoryRow,u],by simp [r,directoryRow,v],
      by simp [r,directoryRow,Seed.Tape.front path],p,q⟩,liftCells cells (fun _ _ => id) more⟩
  intro i h1 h4 h7
  simp [t,Store.put,h1,h4,h7]

end Gaps
end DCH.Unified.Merger.MergerBands
