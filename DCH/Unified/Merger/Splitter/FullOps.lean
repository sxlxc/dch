module
public import DCH.Unified.Merger.Splitter.FullHeader
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.Splitter.Full
open PointerMachine FingerTree.Code.Flow FingerTree24 FingerTree24Mut ClosedTree
open CertRefine hiding Program
open FingerTree24SplitJoin (Rep C_pot_join C_split)
open scoped Classical

def close : Code := Routine.branch (.equal 0 27) (.skip 32 10)
  (Routine.seq 27 closeTreeRoutine (wrap false))
def join : Code := Routine.seq 27 joinCode (wrap true)
def releaseBody : Code := Routine.branch (.equal 29 28) reclaimClosedTreeRoutine reclaimJoined
def reclaim : Code := Routine.seq 27 testInit <| Routine.branch (.equal 0 27)
  (.skip 32 10) (Routine.seq 27 unwrap releaseBody)

theorem cap_min : 1000 ≤ cap := by unfold cap;omega

theorem close_runs {s : Mem} {xs : List Item} {p : ℕ} {h f : Rows} (u : OpenTreeRep s xs p h f) :
    ∃ t q a k, close.Runs s t k (f.keys.card+cap*(1+xs.length)) ∧ t.heap = a ∪ f ∧
      a.Disjoint f ∧ closed (t.reg 0) (values xs) (SplitterIO.allBoth _) q a ∧
      k+q ≤ scale*p+cap*(1+xs.length) := by
  have sz := u.size_le
  have limit := treeRoom xs.length
  by_cases e : xs = []
  · subst xs
    obtain ⟨root,rfl,rfl,_⟩ := emptyInv u
    have test : (Comparison.equal 0 27).target s = some true := by simp [Comparison.target,root,u.null]
    exact ⟨s,0,∅,1,(Routine.branch_runs test (Routine.skip_runs s)).mono le_rfl
      (by rw [List.length_nil] at sz;omega),u.heap,u.disj,.inl ⟨root,rfl,rfl,rfl⟩,by
        rw [List.length_nil,Nat.add_zero,Nat.mul_one,Nat.mul_zero,Nat.zero_add]
        exact le_trans (by decide : 1 ≤ 1000) cap_min⟩
  obtain ⟨_,_,_,root,_⟩ := u.tree e
  have test : (Comparison.equal 0 27).target s = some false := by simp [Comparison.target,root,u.null]
  obtain ⟨v,z,a,k,run,heap,dis,r,fee⟩ := close_single u e
  obtain ⟨t,b,last,out,d,_,rep⟩ := wrap_runs false r heap dis
  have := run.output_size
  have := room xs.length
  exact ⟨t,z,b,_,(Routine.branch_runs test (Routine.seq_runs 27 run last)).mono le_rfl (by omega),
    out,d,rep,by omega⟩

theorem join_contract (s : Mem) (xs ys : Entries) (mid : List Item) (a b g f : Rows) (p q : ℕ)
    (l : Rep (s.reg 0) (s.reg 24) (s.reg 25) xs p a)
    (r : Rep (s.reg 7) (s.reg 8) (s.reg 9) ys q b)
    (n : s.reg 26 = num xs.length) (m : s.reg 10 = num ys.length)
    (pkt : Packet f mid g) (cur : s.reg 31 = firstPtr mid)
    (heap : s.heap = a ∪ b ∪ g) (d : a.Disjoint b) (dg : (a ∪ b).Disjoint g)
    (ord : ((xs ++ values mid ++ ys).map Prod.fst).Pairwise (· < ·)) :
    ∃ t z h k, join.Runs s t k (f.keys.card+cap*(1+xs.length+mid.length+ys.length)) ∧
      t.heap = h ∪ f ∧ h.Disjoint f ∧ closed (t.reg 0) _ (SplitterIO.joined xs (values mid) ys) z h ∧
      k+z ≤ scale*(p+q)+cap*(1+mid.length) := by
  obtain ⟨v,h,run,hv,dh,rep⟩ := join_runs s xs ys mid a b g f p q l r n m pkt cur heap d dg ord
  obtain ⟨t,u,go,out,du,_,full⟩ := wrap_runs true rep hv dh
  have := run.output_size
  have := Nat.mul_le_mul_right (1+xs.length+mid.length+ys.length) cap_min
  have := Nat.mul_le_mul_right mid.length (show moveFee ≤ cap by unfold cap;omega)
  have := cap_min
  exact ⟨t,_,u,_,(Routine.seq_runs 27 run go).mono le_rfl (by omega),out,du,full,
    by rw [savedBlocks,Nat.mul_add cap,mul_one];omega⟩

theorem release_body {j : Bool} {s : Mem} {es c p a f} (r : body j (s.reg 0) es c p a)
    (heap : s.heap = a ∪ f) (d : a.Disjoint f)
    (flag : s.reg 29 = .scalar (number j)) (unit : s.reg 28 = .scalar 1) :
    ∃ t, releaseBody.Runs s t (22*(1+a.keys.card)+1) s.size ∧ t.heap = f := by
  cases j
  · obtain ⟨_,_,⟨_,_,rep⟩,_⟩ := (show Single (s.reg 0) es c p a from r)
    obtain ⟨t,run,out⟩ := reclaimClosedTreeRoutine_runs rep heap d
    have test : (Comparison.equal 29 28).target s = some true := by
      simp [Comparison.target,flag,unit,number]
    exact ⟨t,(Routine.branch_runs test run).mono le_rfl (by simp),out⟩
  · obtain ⟨t,run,out⟩ := reclaim_joined r heap d
    have test : (Comparison.equal 29 28).target s = some false := by
      norm_num [Comparison.target,flag,unit,number]
    exact ⟨t,(Routine.branch_runs test run).mono le_rfl (by simp),out⟩

theorem reclaim_runs (s : Mem) {es c p a f} (r : closed (s.reg 0) es c p a)
    (heap : s.heap = a ∪ f) (d : a.Disjoint f) :
    ∃ t, reclaim.Runs s t (cap*(1+a.keys.card)) s.size ∧ t.heap = f := by
  let v := s.put 27 .nil
  have cp : testInit.Runs s v 1 s.size := Assignment.runs rfl
  have size : v.size = s.size := rfl
  have := Nat.mul_le_mul_right (1+a.keys.card) cap_min
  rcases r with ⟨nil,_,_,rfl⟩ | ⟨j,x,b,hdr,rep⟩
  · have test : (Comparison.equal 0 27).target v = some true := by simp +decide [v,Store.put,Comparison.target,nil]
    exact ⟨v,(Routine.seq_runs 27 cp (Routine.branch_runs test (Routine.skip_runs v))).mono
      (by omega) (by omega),by change s.heap = f;simpa using heap⟩
  have hv : Header j (v.reg 0) x b a := by simpa +decide [v,Store.put] using hdr
  obtain ⟨y,run,hy,dis,root,flag,unit,_⟩ := unwrap_runs hv heap d
  rw [←root] at rep
  obtain ⟨t,last,out⟩ := release_body rep hy dis flag unit
  have := run.output_size
  have := hdr.card
  obtain ⟨_,_,addr,_⟩ := hdr
  have test : (Comparison.equal 0 27).target v = some false := by
    simp +decide [Comparison.target,v,Store.put,addr]
  exact ⟨t,(Routine.seq_runs 27 cp (Routine.branch_runs test (Routine.seq_runs 27 run last))).mono
    (by omega) (by omega),out⟩

end DCH.Unified.Merger.Splitter.Full
