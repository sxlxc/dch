module
public import DCH.Unified.Merger.Splitter.FullSingle
public import DCH.Unified.Merger.Splitter.JoinedOps
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.Full
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut ClosedTree
open CertRefine hiding Program
open FingerTree24SplitJoin (Rep C_pot_join C_split)
open scoped Classical

def body (j : Bool) : SplitterIO.ClosedRep := if j then JoinedRep else Single
def number (j : Bool) : ℝ := if j then 2 else 1
def Header (j : Bool) (w x : Word) (a h : Rows) : Prop :=
  ∃ i, ∃ r : Record, w = .ptr i ∧ i ∉ a ∧ r 0 = Word.scalar (number j) ∧ r 9 = x ∧ h = a.insert i r

def closed : SplitterIO.ClosedRep := fun w es c p h =>
  (w = .nil ∧ es = [] ∧ p = 0 ∧ h = ∅) ∨
  ∃ j x a, Header j w x a h ∧ body j x es c p a

def cap := treeBudget + treeFee + joinedFee + moveFee + 1000
def wrapStep (j : Bool) : Micro := .seqList [.alloc 31,.const (number j) 29,.write 31 0 29,
  .write 31 9 0,.copy 31 0,.clear 29]
def wrap (j : Bool) := (wrapStep j).toRoutine 27
def unwrapStep : Micro := .seqList [.read 0 0 29,.read 0 9 31,.free 0,.copy 31 0,
  .const 1 28,.clear 27]
def unwrap := unwrapStep.toRoutine 27

variable {s : Mem} {a h f : Rows} {j : Bool} {w x : Word} {es : Entries}
  {c : ProtectedColoring es.length} {p : ℕ}

theorem Header.card (r : Header j w x a h) : h.keys.card = a.keys.card+1 := by
  obtain ⟨_,_,_,fresh,_,_,rfl⟩ := r
  exact keys_insert_card_of_notMem _ (fun m => fresh (Finmap.mem_keys.mp m))

theorem sorted (r : closed w es c p h) : (es.map Prod.fst).Pairwise (· < ·) := by
  rcases r with ⟨_,rfl,_⟩ | ⟨j,x,a,_,rep⟩
  · simp
  cases j
  · obtain ⟨_,_,z,_⟩ := (show Single x es c p a from rep)
    exact z.sorted
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ord,_⟩ := (show JoinedRep x es c p a from rep)
    exact ord

theorem room (n : ℕ) : treeBudget*(1+n)+1000*(1+n) ≤ cap*(1+n) := by
  rw [←Nat.add_mul]
  exact Nat.mul_le_mul_right _ (by unfold cap;omega)

theorem treeRoom (n : ℕ) : C scale*(1+n)+1000*(1+n) ≤ cap*(1+n) := by
  apply le_trans _ (room n)
  have := Nat.mul_le_mul_right (1+n) (show C scale ≤ treeBudget by unfold treeBudget;omega)
  omega

theorem space (r : closed w es c p h) : h.keys.card ≤ cap*(1+es.length) := by
  rcases r with ⟨_,_,_,rfl⟩ | ⟨j,x,a,hdr,rep⟩
  · exact Nat.zero_le _
  rw [hdr.card]
  apply le_trans _ (treeRoom es.length)
  cases j
  · obtain ⟨_,_,z,_⟩ := (show Single x es c p a from rep)
    have := z.space
    omega
  · have := (show JoinedRep x es c p a from rep).space
    omega

theorem wrap_runs (j : Bool) (r : body j (s.reg 0) es c p a) (heap : s.heap = a ∪ f)
    (d : a.Disjoint f) :
    ∃ t h, (wrap j).Runs s t 11 (s.size+1) ∧ t.heap = h ∪ f ∧ h.Disjoint f ∧
      t.reg 29 = .nil ∧ closed (t.reg 0) es c p h := by
  let i := s.heap.keys.sup Nat.succ
  let row : Record := Function.update (Function.update (fun _ => Word.nil) 0 (.scalar (number j))) 9 (s.reg 0)
  let t : Mem := ⟨((((s.put 31 (.ptr i)).put 29 (.scalar (number j))).put 0 (.ptr i)).put 29 .nil).reg,s.heap.insert i row⟩
  have ev : (wrapStep j).exec s = some t := by
    simp +decide [wrapStep,Step.seqList,Step.exec,Store.put,t,row,i]
  have fresh : i ∉ a ∪ f := by rw [←heap];exact fresh_notMem_heap _
  have na : i ∉ a := fun m => fresh (Finmap.mem_union.mpr (.inl m))
  have nf : i ∉ f := fun m => fresh (Finmap.mem_union.mpr (.inr m))
  have eq : t.heap = a.insert i row ∪ f := by change s.heap.insert i row = _;rw [heap,Finmap.insert_union]
  exact ⟨t,_,(Step.sound _ _ ev).1,eq,rows_disjoint_insert_left d nf,by simp [t,Store.put],
    .inr ⟨j,_,a,⟨i,row,by simp +decide [t,Store.put],na,by simp +decide [row],by simp [row],rfl⟩,r⟩⟩

theorem unwrap_runs (r : Header j (s.reg 0) x a h) (heap : s.heap = h ∪ f)
    (d : h.Disjoint f) :
    ∃ t, unwrap.Runs s t 11 s.size ∧ t.heap = a ∪ f ∧ a.Disjoint f ∧ t.reg 0 = x ∧
      t.reg 29 = .scalar (number j) ∧ t.reg 28 = .scalar 1 ∧
      t.reg 4 = s.reg 4 ∧ t.reg 5 = s.reg 5 := by
  obtain ⟨i,row,addr,fresh,val,link,rfl⟩ := r
  have nf : i ∉ f := d _ (Finmap.mem_insert.mpr (.inl rfl))
  have df : a.Disjoint f := fun k m => d k (Finmap.mem_insert.mpr (.inr m))
  have ng : i ∉ a ∪ f := fun m => (Finmap.mem_union.mp m).elim fresh nf
  have eq : s.heap = (a ∪ f).insert i row := by rw [heap,Finmap.insert_union]
  have del : s.heap.erase i = a ∪ f := by
    rw [eq]
    apply Finmap.ext_lookup
    intro k
    by_cases e : k = i
    · subst k;rw [Finmap.lookup_erase,Finmap.lookup_eq_none.mpr ng]
    rw [Finmap.lookup_erase_ne e,Finmap.lookup_insert_of_ne _ e]
  let t : Mem := ⟨(((((s.put 29 (.scalar (number j))).put 31 x).put 0 x).put 28
    (.scalar 1)).put 27 .nil).reg,a ∪ f⟩
  have lk : s.heap.lookup i = some row := by rw [eq,Finmap.lookup_insert]
  have ev : unwrapStep.exec s = some t := by
    simp +decide [unwrapStep,Step.seqList,Step.exec,Store.put,addr,lk,val,link,
      Finmap.mem_of_lookup_eq_some lk,del,t]
  refine ⟨t,(Step.sound _ _ ev).1,rfl,df,?_⟩
  simp +decide [t,Store.put]

end DCH.Unified.Merger.Splitter.Full
