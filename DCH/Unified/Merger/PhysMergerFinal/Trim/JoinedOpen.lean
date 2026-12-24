module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.JoinedDrain
import Mathlib.Tactic

/-! Present the two remaining trees in traversal order while keeping
both sets of fingers. The far tree determines the surviving color guard. -/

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

def Two (s : Mem) (back : Bool) (es : Entries) (far credit : ℕ) (f : Rows) :=
  ∃ l r p q a b, es = l ++ r ∧ r.length = far ∧
    credit = walkReserve (traversal back l) p + walkReserve (traversal back r) q ∧
    Rep (s.reg 0) (s.reg 24) (s.reg 25) (traversal back l) p a ∧
    Rep (s.reg 7) (s.reg 8) (s.reg 9) (traversal back r) q b ∧
    Split s.heap a (b ∪ f) ∧ b.Disjoint f ∧ s.reg 27 = .nil

def Guards {n : ℕ} (back : Bool) (c : ProtectedColoring n) (far : ℕ) : Prop :=
  if back then c.redEnd.val ≤ far else n ≤ c.beforeBlue.val + far

def total (es : Entries) (phi : ℕ) := rate_sp * phi + I_walk * es.length

theorem two_of_pair (pair : Pair s xs zs p q a b f) (back : Bool) :
    Two s back (traversal back (values xs) ++ traversal back (values zs)) zs.length
      (walkReserve (values xs) p + walkReserve (values zs) q) f := by
  have rev (items : Entries) : traversal back (traversal back items) = items := by
    cases back <;> simp [traversal]
  refine ⟨_,_,p,q,a,b,rfl,?_,?_,?_,?_,⟨pair.main.heap,pair.main.disj⟩,pair.dis,pair.main.null⟩
  · cases back <;> simp [traversal,values]
  · rw [rev,rev]
  · rw [rev];exact pair.main.rep
  rw [rev];exact pair.side.rep

theorem debit {x y z w r : ℕ} {l m : Entries}
    (cost : w+scale*r ≤ scale*p+packetFee*y+fee)
    (orig : es.length = x+y+z) (len : l.length = z) (more : m.length = x+y) :
    w + (walkReserve l q + walkReserve m r) ≤
      total es (joinedPhi p q x y z) + rate_sp * fee := by
  have grow := sizeCredit_many x y
  have move := Nat.mul_le_mul_right y (show packetFee ≤ moveFee by unfold moveFee;omega)
  have paid : w + (openPhi l q + openPhi m r) ≤ joinedPhi p q x y z + fee := by
    rw [openPhi,openPhi,joinedPhi,savedBlocks,Nat.mul_add,len,more]
    omega
  have pay := Full.weighted (c:=coreOracleCost) paid
  change w + rate_sp * (openPhi l q + openPhi m r) ≤ rate_sp * (joinedPhi p q x y z + fee) at pay
  rw [Nat.mul_add,Nat.mul_add] at pay
  simp only [total,walkReserve,fastSplitter.openPhi_spec,orig,len,more,Nat.mul_add]
  omega

def prepare (back : Bool) : ClosedTree.Program :=
  seq (liftCode unpack) (seq (liftCode (resetCursors.toRoutine 27)) (drain back))

theorem prepare_runs {h : Rows} {phi : ℕ}
    (tree : Wrapped true JoinedRep (s.reg 0) es c phi h) (sp : Split s.heap h f)
    (back : Bool) :
    ∃ t far credit w, Run (prepare back) s t w (s.size+2*es.length+1) ∧
      Two t back (traversal back es) far credit f ∧ Guards back c far ∧
      (es.map Prod.fst).Pairwise (· < ·) ∧
      w + credit ≤ total es phi + rate_sp * fee + 32 := by
  obtain ⟨v,d,header,rep⟩ := tree
  obtain ⟨u,start,hp,dis,k⟩ := unpack_runs header sp.eq sp.sep
  obtain ⟨m,xs,ys,zs,p,q,a,g,b,init,blocks,_,_,eq,ord,valid,rfl,_⟩ := reset_runs k rep hp dis
  have space : f.keys.card ≤ s.size := by
    rw [Store.size,sp.eq,rows_union_card sp.sep];omega
  have len := size_eq eq
  rw [List.length_append,List.length_append] at len
  have sort : ((xs ++ ys ++ zs).map Item.key).Pairwise (· < ·) := by
    rw [←eq] at ord
    simpa [values,Function.comp_def] using ord
  have peak : max s.size (max u.size (f.keys.card+2*length3 xs ys zs+1)) ≤
      s.size+2*es.length+1 := by
    have := start.output_size
    unfold length3
    omega
  cases back
  · rw [List.append_assoc,List.map_append,List.pairwise_append] at sort
    obtain ⟨t,rs,q',h,w,run,pair,vals,cost⟩ := east blocks sort.2.1
    have count : rs.length = ys.length + zs.length := by simpa [values] using size_eq vals
    have pay := debit (l:=values xs) (m:=values rs) (q:=p) (x:=zs.length)
      cost (by omega : es.length = zs.length+ys.length+xs.length)
      (by simp [values]) (by simp [values,count,Nat.add_comm])
    rw [show joinedPhi q p zs.length ys.length xs.length = joinedPhi p q xs.length ys.length zs.length by
      simp only [joinedPhi,savedBlocks,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm]] at pay
    refine ⟨t,rs.length,walkReserve (values xs) p + walkReserve (values rs) q',_,((lifted start).seq ((lifted init).seq run)).mono le_rfl peak,
      ?_,?_,ord,?_⟩
    · have two := two_of_pair pair false
      rw [show traversal false es = traversal false (values xs) ++ traversal false
        (values rs) by rw [←eq,vals];simp [values,traversal]]
      exact two
    · change es.length ≤ c.beforeBlue.val + rs.length
      have := valid.bracket.lower
      omega
    omega
  rw [List.map_append,List.pairwise_append] at sort
  obtain ⟨t,rs,p',h,w,run,pair,vals,cost⟩ := west blocks sort.1
  have count : rs.length = xs.length + ys.length := by simpa [values] using size_eq vals
  have pay := debit (l:=values zs) (m:=values rs) (q:=q) cost len.symm
    (by simp [values]) (by simp [values,count])
  refine ⟨t,rs.length,walkReserve (values zs) q + walkReserve (values rs) p',_,((lifted start).seq ((lifted init).seq run)).mono le_rfl peak,
    ?_,?_,ord,?_⟩
  · have two := two_of_pair pair true
    rw [show traversal true es = traversal true (values zs) ++ traversal true (values rs) by
      rw [←eq,vals];simp [values,traversal]]
    exact two
  · change c.redEnd.val ≤ rs.length
    rw [count]
    exact valid.bracket.upper
  omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Trim.Joined
