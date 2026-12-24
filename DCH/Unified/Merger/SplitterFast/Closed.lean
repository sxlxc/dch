module
public import DCH.Unified.Merger.SplitterFast.Single
public import DCH.Unified.Merger.SplitterFast.Vacant
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SplitterFast
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem
open FingerTree24SplitJoin (Rep C_split)
open scoped Classical


def body (j : Bool) : Body := if j then JoinedRep else Single
def closed : SplitterIO.ClosedRep := fun w es c p h =>
  (w = .nil ∧ es = [] ∧ p = 0 ∧ h = ∅) ∨ es ≠ [] ∧ ∃ j, Wrapped j (body j) w es c p h

def C_mid := moveFee + C_open
def cap := singleFee + joinedFee + C_mid + C_build + C_mut + 1000
theorem cap_min : 1000 ≤ cap := by unfold cap;omega
theorem room (n : ℕ) : 1000*(1+n) ≤ cap*(1+n) := Nat.mul_le_mul_right _ cap_min

variable {s : Mem} {w : Word} {v : Regs} {a h f : Rows} {p : ℕ}
  {es : Entries} {c : ProtectedColoring es.length}

theorem sorted (g : closed w es c p h) : (es.map Prod.fst).Pairwise (· < ·) := by
  rcases g with ⟨_,rfl,_⟩|⟨_,j,v,b,_,rep⟩
  · simp
  cases j
  · obtain ⟨xs,q,_,rfl,sh,_⟩ := (show Single v es c p b from rep)
    generalize v 0 = root at sh
    cases sh with
    | empty => simp [values]
    | live tree =>
      obtain ⟨_,_,_,_,_,ord,_⟩ := tree
      simpa [values,Function.comp_def] using ord
  · obtain ⟨_,_,_,_,_,_,_,_,_,ord,_⟩ := (show JoinedRep v es c p b from rep)
    exact ord

theorem space (g : closed w es c p h) : h.keys.card ≤ cap*(1+es.length) := by
  rcases g with ⟨_,_,_,rfl⟩|⟨_,j,v,b,hdr,rep⟩
  · exact Nat.zero_le _
  rw [hdr.card]
  apply le_trans _ (room _)
  cases j
  · obtain ⟨xs,q,_,eq,sh,_⟩ := (show Single v es c p b from rep)
    rw [←size_eq eq]
    generalize v 0 = root at sh
    cases sh with
    | empty => simp
    | live tree => have := tree.card_le;omega
  · have := (show JoinedRep v es c p b from rep).space
    omega

theorem closed_empty {c' : ProtectedColoring ([] : Entries).length} (g : closed w [] c' p h) :
    w = .nil ∧ p = 0 ∧ h = ∅ := by
  rcases g with ⟨e,_,val,out⟩|⟨ne,_⟩
  · exact ⟨e,val,out⟩
  exact (ne rfl).elim

theorem join_runs (s : Mem) (xs ys : Entries) (mid : List Item) (a b g f : Rows) (p q : ℕ)
    (l : Rep (s.reg 0) (s.reg 24) (s.reg 25) xs p a)
    (r : Rep (s.reg 7) (s.reg 8) (s.reg 9) ys q b)
    (pkt : Packet f mid g) (cur : s.reg 31 = firstPtr mid)
    (heap : s.heap = a ∪ b ∪ g) (d : a.Disjoint b) (dg : (a ∪ b).Disjoint g)
    (ord : ((xs ++ values mid ++ ys).map Prod.fst).Pairwise (· < ·)) :
    ∃ t z h k, join.Runs s t k (f.keys.card+cap*(1+xs.length+mid.length+ys.length)) ∧
      t.heap = h ∪ f ∧ h.Disjoint f ∧ closed (t.reg 0) _ (SplitterIO.joined xs (values mid) ys) z h ∧
      k+z ≤ openPhi xs p + openPhi ys q + cap*(1+mid.length) := by
  let u := vacantState s
  have start : (vacancy.toRoutine 27).Runs s u 5 s.size := vacancy_runs s
  have test : u.reg 30 = u.reg 27 ↔ xs ++ values mid ++ ys = [] := vacancy_test l r cur
  have us : u.size = s.size := rfl
  by_cases e : xs ++ values mid ++ ys = []
  · have br : (Comparison.equal 30 27).target u = some true := by
      simp [Comparison.target,test.mpr e]
    simp [values] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    cases pkt
    have eq : s.heap = g := by rw [heap,(root_nil l).2 rfl,(root_nil r).2 rfl];simp
    have nil := (root_nil l).1.mpr rfl
    have sz : s.size = g.keys.card := by rw [Store.size,eq]
    have := cap_min
    refine ⟨u,0,∅,7,(Routine.seq_runs 27 start (Routine.branch_runs br (Routine.skip_runs u))).mono
      le_rfl (by omega),?_,fun _ m _ => Finmap.notMem_empty m,.inl ⟨?_,rfl,rfl,rfl⟩,?_⟩
    · change s.heap = _;simpa using eq
    · simp +decide [u,vacantState,Store.put,nil]
    · rw [List.length_nil,Nat.add_zero,Nat.mul_one];omega
  have br : (Comparison.equal 30 27).target u = some false := by
    simp [Comparison.target,mt test.mp e]
  obtain ⟨t,h,run,out,dis,rep⟩ := join_base u xs ys mid a b g f p q
    (by simpa +decide [u,vacantState,Store.put] using l)
    (by simpa +decide [u,vacantState,Store.put] using r)
    pkt (by simp +decide [u,vacantState,Store.put,cur]) heap d dg ord
  have sz := run.input_size
  have := room (xs.length+mid.length+ys.length)
  rw [←Nat.add_assoc,←Nat.add_assoc] at this
  refine ⟨t,_,h,42,(Routine.seq_runs 27 start (Routine.branch_runs br run)).mono le_rfl
    (by omega),out,dis,.inr ⟨e,true,rep⟩,?_⟩
  have le := Nat.mul_le_mul_right mid.length (show C_mid ≤ cap by unfold cap;omega)
  rw [C_mid,Nat.add_mul] at le
  rw [joinedPhi,savedBlocks,Nat.mul_add scale,openPhi,openPhi,Nat.mul_add cap,mul_one]
  have := cap_min;omega
