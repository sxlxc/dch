module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.JoinedWalk
import Mathlib.Tactic

/-! Publish a single open tree after a cut reaching the far side.
Otherwise repack the two surviving trees with an empty middle deque. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Trim.Joined
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Split)
open FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep)
open SplitterFast
open Splitter.Full (Side protect overlay protect_runs flip_runs)
open scoped Classical

variable {s t : Mem} {xs ys zs : List Item} {p q : ℕ} {a g b f : Rows}
  {es : Entries} {c : ProtectedColoring es.length}
open DisjointCoreTwoPhase (traversal)

variable {back : Bool} {l r : Entries} {far credit : ℕ}

def Packed (s : Mem) (back : Bool) (es : Entries) (far phi : ℕ) (h : Rows) (cl : Bool) :=
  if cl then s.reg 29 = .scalar 1 ∧ es ≠ [] ∧ ∃ c,
    Wrapped true JoinedRep (s.reg 0) es c phi h ∧
    c.redEnd.val = c.beforeBlue.val ∧
    (if back then c.redEnd.val = far else c.redEnd.val + far = es.length)
  else s.reg 29 = .nil ∧ ∃ n,
    Rep (s.reg 0) (s.reg 24) (s.reg 25) es n h ∧ phi = openPhi es n

def packPair : Code := Routine.seq 27 ((Step.clear (R:=32) (F:=10) 31).toRoutine 27)
  (Routine.seq 27 joinCode ((Step.const 1 29).toRoutine 27))

theorem seal_runs (left : Rep (s.reg 0) (s.reg 24) (s.reg 25) l p a)
    (right : Rep (s.reg 7) (s.reg 8) (s.reg 9) r q b)
    (sp : Split s.heap a (b ∪ f)) (dis : b.Disjoint f)
    (ne : l ++ r ≠ []) (ord : ((l ++ r).map Prod.fst).Pairwise (· < ·))
    (back : Bool) :
    ∃ t phi h, packPair.Runs s t 39 (f.keys.card+2*(l ++ r).length+9) ∧
      Split t.heap h f ∧ Packed t back (l ++ r) (if back then l.length else r.length) phi h true ∧
      total (l ++ r) phi = walkReserve l p + walkReserve r q := by
  let u := s.put 31 .nil
  have start : ((Step.clear (R:=32) (F:=10) 31).toRoutine 27).Runs s u 1 s.size :=
    (Step.sound _ _ rfl).1
  obtain ⟨d,df⟩ := (Finmap.disjoint_union_right ..).mp sp.sep
  obtain ⟨v,h,go,heap,sep,tree⟩ := join_base u l r [] a b f f p q
    (by simpa +decide [u,Store.put] using left) (by simpa +decide [u,Store.put] using right)
    .nil (by simp [u,Store.put,firstPtr,optPtr]) (by rw [Finmap.union_assoc];exact sp.eq)
    d ((Finmap.disjoint_union_left ..).mpr ⟨df,dis⟩) (by simpa [values] using ord)
  let t := v.put 29 (.scalar 1)
  have last : ((Step.const 1 29).toRoutine 27).Runs v t 1 v.size := (Step.sound _ _ rfl).1
  have size : s.size ≤ f.keys.card+2*(l.length+0+r.length)+9 := go.input_size
  let phi := joinedPhi p q l.length 0 r.length
  refine ⟨t,phi,h,(Routine.seq_runs 27 start (Routine.seq_runs 27 go last)).mono le_rfl
    (by have := go.output_size;simp only [List.length_append,List.length_nil] at *;omega),
    ⟨heap,sep⟩,?_,?_⟩
  · rw [Packed,ite_eq_left rfl]
    have fresh : l ++ values [] ++ r = l ++ r := by simp [values]
    have build {items : Entries} {c : ProtectedColoring items.length}
        (eq : items = l ++ r) (hd : Wrapped true JoinedRep (v.reg 0) items c phi h)
        (one : c.redEnd.val = l.length) (two : c.beforeBlue.val = l.length) :
        ∃ c, Wrapped true JoinedRep (t.reg 0) (l ++ r) c phi h ∧
          c.redEnd.val = c.beforeBlue.val ∧
          (if back then c.redEnd.val = (if back then l.length else r.length)
            else c.redEnd.val + (if back then l.length else r.length) = (l ++ r).length) := by
      subst items
      refine ⟨c,by simpa +decide [t,Store.put] using hd,one.trans two.symm,?_⟩
      cases back <;> simp [one]
    exact ⟨rfl,ne,build fresh tree rfl rfl⟩
  simp only [total,phi,joinedPhi,savedBlocks,walkReserve,fastSplitter.openPhi_spec,
    openPhi,List.length_append,Nat.mul_add,Nat.mul_zero]
  omega

def finish (back : Bool) : ClosedTree.Program :=
  branch 7 27 (liftCode ((Step.clear (R:=32) (F:=10) 29).toRoutine 27))
    (if back then seq flipCode (liftCode packPair) else liftCode packPair)

theorem finish_runs (u : Two s back es far credit f)
    (ord : ((traversal back es).map Prod.fst).Pairwise (· < ·)) :
    ∃ t phi h cl, Run (finish back) s t 64 (max s.size (f.keys.card+2*es.length+9)) ∧
      Split t.heap h f ∧ Packed t back (traversal back es) far phi h cl ∧ (cl = true → far ≠ 0) ∧
      total (traversal back es) phi ≤ credit := by
  obtain ⟨l,r,p,q,a,b,rfl,rfl,rfl,first,last,sp,dis,nil⟩ := u
  by_cases e : r = []
  · subst r
    have test : s.reg 7 = s.reg 27 := ((root_nil last).1.mpr (by cases back <;> rfl)).trans nil.symm
    have empty := (root_nil last).2 (by cases back <;> rfl)
    rw [empty,Finmap.empty_union] at sp
    let t := s.put 29 .nil
    have done : ((Step.clear (R:=32) (F:=10) 29).toRoutine 27).Runs s t 1 s.size :=
      (Step.sound _ _ rfl).1
    rw [List.append_nil]
    refine ⟨t,openPhi (traversal back l) p,a,false,(Run.yes test (lifted done)).mono
      (by decide) (by omega),sp,?_,by simp,Nat.le_add_right _ _⟩
    exact ⟨rfl,p,by simpa +decide [t,Store.put] using first,rfl⟩
  have ne : traversal back r ≠ [] := by cases back <;> simp [traversal,e]
  have test : s.reg 7 ≠ s.reg 27 := by rw [nil];exact mt (root_nil last).1.mp ne
  cases back
  · obtain ⟨t,phi,h,go,part,packed,price⟩ := seal_runs first last sp dis
      (by simp [ne]) ord false
    exact ⟨t,phi,h,true,(Run.no test (lifted go)).mono (by decide) le_rfl,part,packed,by simp [e],price.le⟩
  obtain ⟨v,flip,k⟩ := flip_runs s
  obtain ⟨eq,d,df⟩ := Full.flipHeap sp.eq sp.sep dis
  have new_ : Rep (v.reg 0) (v.reg 24) (v.reg 25) (traversal true r) q b := by
    rw [k.root,k.left,k.right];exact last
  have old : Rep (v.reg 7) (v.reg 8) (v.reg 9) (traversal true l) p a := by
    rw [k.back,k.first,k.last];exact first
  have rev : traversal true (l ++ r) = traversal true r ++ traversal true l := by simp [traversal]
  rw [rev] at ord ⊢
  obtain ⟨t,phi,h,go,part,packed,price⟩ := seal_runs new_ old ⟨k.heap.trans eq,d⟩ df
    (by simp [ne]) ord true
  refine ⟨t,phi,h,true,(Run.no test ((lifted flip).seq (lifted go))).mono (by decide)
    (by simp [traversal,Nat.add_comm]),part,?_,by simp [e],?_⟩
  · simpa [traversal] using packed
  rw [price,Nat.add_comm]

end DCH.Unified.Merger.PhysMergerFinal.Start.Trim.Joined
