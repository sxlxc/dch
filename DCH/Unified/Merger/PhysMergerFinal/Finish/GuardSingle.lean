module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardChain
import Mathlib.Tactic

/-! A physical single splitter records the exact two guard positions. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
namespace GuardLift
open PointerMachine HeapFrame DCH.Merger
open TieBookWrapper (Heap Row Split)
open FingerTree.Code.Flow FingerTree24 FingerTree24Mut Splitter Splitter.ClosedTree
open CertRefine hiding Program Mem Row
open SplitterFast
open scoped Classical
open CertRefine.Seed (Contains)
variable {xs ys zs : List Item} {p q : ℕ} {a g b f h : Rows}
  {es fs : Entries} {c : ProtectedColoring es.length} {w : Word} {v u : Regs}
set_option maxRecDepth 4096
set_option maxHeartbeats 600000


variable {i j : Bool} {d : ProtectedColoring fs.length} {k : Rows}

theorem ptr_index {l r : ℕ} (nd : (xs.map Item.addr).Nodup)
    (a : l ≤ xs.length + 1) (b : r ≤ xs.length + 1) (between : 0 < min l r ∨ max l r ≤ xs.length)
    (eq : ptr xs l = ptr xs r) : l = r := by
  by_cases lp : l = 0
  · by_contra lr
    rw [lp,ptr_zero,ptr_item (by omega) (by omega)] at eq
    contradiction
  by_cases rp : r = 0
  · rw [rp,ptr_zero,ptr_item (by omega) (by omega)] at eq
    contradiction
  by_cases lo : xs.length < l
  · by_contra lr
    have h : l = xs.length + 1 := by omega
    rw [h,ptr_past,ptr_item (by omega) (by omega)] at eq
    contradiction
  by_cases ro : xs.length < r
  · have h : r = xs.length + 1 := by omega
    rw [h,ptr_past,ptr_item (by omega) (by omega)] at eq
    contradiction
  rw [ptr_item (by omega : 0 < l) (by omega),ptr_item (by omega) (by omega)] at eq
  have idx : l-1 = r-1 :=
    (nd.getElem_inj_iff (hi:=by simp;omega) (hj:=by simp;omega)).mp (by
      simpa only [List.getElem_map] using Word.ptr.inj eq)
  omega

theorem header (hdr : Header i w v a g) (inc : Contains g h) :
    Contains a h ∧ ∃ n, w = .ptr n ∧ h.lookup n = some (snap v i) := by
  obtain ⟨n,rfl,fresh,rfl⟩ := hdr
  refine ⟨?_,n,rfl,inc _ _ (Finmap.lookup_insert ..)⟩
  intro j r eq
  have ne : j ≠ n := fun e => fresh (e ▸ Finmap.mem_of_lookup_eq_some eq)
  exact inc _ _ (by rwa [Finmap.lookup_insert_of_ne _ ne])

theorem compare_header (hdr : Header i w v a g) (other : Header j w u b k)
    (inc : Contains g h) (sub : Contains k h) :
    i = j ∧ snap v i = snap u j ∧ Contains a h ∧ Contains b h := by
  obtain ⟨ca,n,addr,row⟩ := header hdr inc
  obtain ⟨cb,n',addr',row'⟩ := header other sub
  cases Word.ptr.inj (addr.symm.trans addr')
  have eq := Option.some.inj (row.symm.trans row')
  have kind : Splitter.Full.number i = Splitter.Full.number j := Word.scalar.inj (congrFun eq 9)
  exact ⟨by cases i <;> cases j <;> first | rfl | norm_num [Splitter.Full.number] at kind,eq,ca,cb⟩

theorem single (one : Single v es c p a) (two : Single u fs d q b)
    (same : snap v false = snap u false) (inc : Contains a h) (sub : Contains b h) :
    es = fs ∧ Single u es c q b := by
  obtain ⟨xs,r,m,vals,rep,first,_,⟨l,j,live⟩,_⟩ := one
  obtain ⟨ys,s,n,vals',rep',left,right,⟨l',j',other⟩,fee⟩ := two
  obtain ⟨chain,nd⟩ := shape_chain rep inc
  have identical : xs = ys := chain.same (shape_chain rep' sub).1
    (first.symm.trans ((show v 24 = u 24 from congrFun same 1).trans left))
  subst ys
  have hl := live.guard.ordered
  have hj := live.guard.bound
  have hl' := other.guard.ordered
  have hj' := other.guard.bound
  have low : l = l' := ptr_index nd (by omega) (by omega) (.inr (by omega))
    (live.left.symm.trans ((show v 9 = u 9 from congrFun same 6).trans other.left))
  have high : j = j' := ptr_index nd hj hj' (.inl (by omega))
    (live.right.symm.trans ((show v 10 = u 10 from congrFun same 7).trans other.right))
  subst l' j'
  exact ⟨vals.symm.trans vals',xs,s,n,vals,rep',left,right,
    ⟨l,j,other.loc,other.left,other.right,live.guard⟩,fee⟩

end GuardLift
end DCH.Unified.Merger.PhysMergerFinal.Finish
