module
public import DCH.Unified.Merger.ColumnRay.RealPosition
public import DCH.Unified.Merger.ColumnRay.Bank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay.Exact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open PerturbCmp
open scoped Classical

variable {s : StoreCol} {o f : Rows} {phi : ℕ} {l r : List Loc} {wall : Bool}
  {q : Query} {xs ys : List Item}

open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)

def divide : Splitter.Code := ifEq 1 27 (.skip _ _) (splitAtLogRoutine.bank 4)
def peak (f : Rows) (n : ℕ) := f.keys.card + 2*n + C_sp
def toll (a b : ℕ) := C_split*(1+Nat.log 2 (min a b+1))

theorem divide_runs {u : Splitter.Mem} {root : Word}
    (m : Model root (xs++ys) phi o) (hp : u.heap = o ∪ f) (ds : o.Disjoint f)
    (ends : Ends u.reg xs ys) (rt : u.reg 0 = root) (empty : u.reg 2 = .nil)
    (pivot : u.reg 1 = endWord false ys) (nil : u.reg 27 = .nil) :
    ∃ t a b p z k, divide.Runs u t k (peak f (xs.length+ys.length)) ∧
      t.heap = a ∪ b ∪ f ∧ a.Disjoint b ∧ (a ∪ b).Disjoint f ∧
      Rep (t.reg 0) (t.reg 29) (t.reg 31) (entries xs) p a ∧
      Rep (t.reg 2) (t.reg 28) (t.reg 30) (entries ys) z b ∧
      k + rate_col*(p+z) ≤ rate_col*phi + toll xs.length ys.length + 1 := by
  have le : u.size ≤ peak f (xs.length + ys.length) := by
    have card := m.card_le
    rw [List.length_append] at card
    rw [Store.size,hp,rows_union_card ds,peak];omega
  cases ys with
  | nil =>
    rw [List.append_nil] at m
    have eq : u.reg 1 = u.reg 27 := pivot.trans nil.symm
    refine ⟨u,o,∅,phi,0,1,(ifEq_true eq (Routine.skip_runs u)).mono le_rfl
      (max_le le le),by simpa using hp,fun _ _ h => Finmap.notMem_empty h,by simpa using ds,
      ?_,?_,by simp;omega⟩
    · rw [rt,ends.first,ends.pred];exact m.toRep
    rw [empty,ends.succ,ends.last]
    exact .inl ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cons y ys =>
    rcases m with ⟨_,bad,_⟩|⟨n,root',tree⟩
    · simp at bad
    have ne : u.reg 1 ≠ u.reg 27 := by rw [pivot,nil];simp [endWord,optPtr]
    obtain ⟨v,a,b,p,z,k,run,heap,ab,df,ma,mb,bill,_⟩ :=
      splitAtLogRoutine_runs (s:=u.base (R:=28) (K:=4)) tree hp ds (rt.trans root') pivot
    have call := splitAtLogRoutine.bank_runs (u.extra (R:=28) (K:=4)) run
    rw [Store.extend_base] at call
    refine ⟨_,a,b,p,z,_,(ifEq_false ne call).mono le_rfl (max_le le le_rfl),heap,ab,df,?_,?_,?_⟩
    · change Rep (v.reg srcRoot) (u.reg 29) (u.reg 31) _ _ _
      rw [ends.first,ends.pred];exact ma.toRep
    · change Rep (v.reg accRoot) (u.reg 28) (u.reg 30) _ _ _
      rw [ends.succ,ends.last];exact mb.toRep
    unfold toll rate_col;omega

def cut (w : Bool) : Program := .seq (port 27) (rawSeek w)
  (.seq (port 27) (stage.toRoutine (port 27)) (embed divide))

structure Halves (g : Fin 32 → Word) (l r : List Loc) (a b : Rows) (p z : ℕ) : Prop where
  left : ColumnTree (g 0) (g 29) (g 31) l p a
  right : ColumnTree (g 2) (g 28) (g 30) r z b

theorem cut_runs (c : Core s xs ys phi o f) (ex : entries xs = columns l)
    (ey : entries ys = columns r) (args : q.loaded s) (ready : q.ready f)
    (loc : ∀ v ∈ l++r, Locator f v) (part : Partition (test wall q) l r)
    (sort : ((l++r).map key).Pairwise (· < ·)) :
    ∃ t a b p z k, (cut wall).Runs s t k (peak f (l.length+r.length)) ∧
      t.heap = a ∪ b ∪ f ∧ a.Disjoint b ∧ (a ∪ b).Disjoint f ∧
      Halves (low t).reg l r a b p z ∧ (∀ i, i ≠ 27 → bankRegs t i = bankRegs s i) ∧
      k + rate_col*(p+z) ≤ rate_col*phi + toll l.length r.length +
        seekCost wall l.length r.length + 20 := by
  obtain ⟨u,one,ku,ptr⟩ := rawSeek_runs c ex ey args ready loc part sort
  obtain ⟨v,two,kv,e,g,h,j,n⟩ := stage_runs c ku ptr
  obtain ⟨y,a,b,p,z,k,go,hp,ab,df,ma,mb,bill⟩ :=
    divide_runs (u:=low v) c.model (kv.heap.trans (ku.heap.trans c.heap)) c.sep e g h j n
  obtain ⟨t,three,out,kt⟩ := embed_runs (s:=v) go
  have lx : xs.length = l.length := by simpa [entries,columns] using congrArg List.length ex
  have ly : ys.length = r.length := by simpa [entries,columns] using congrArg List.length ey
  rw [←lx,←ly]
  have le : v.size ≤ _ := three.input_size
  rw [kv.size,ku.size] at le
  refine ⟨t,a,b,p,z,_,(Routine.seq_runs _ one (Routine.seq_runs _ two three)).mono
    le_rfl (by rw [ku.size];exact max_le le (max_le le le_rfl)),
    (congrArg Store.heap out).trans hp,ab,df,?_,?_,by omega⟩
  · rw [out];rw [ex] at ma;rw [ey] at mb;exact ⟨ma,mb⟩
  intro i hi
  exact (congrFun kt _).trans ((congrFun kv.bank i).trans (ku.bank i hi))

end DCH.Unified.Merger.ColumnRay.Exact
