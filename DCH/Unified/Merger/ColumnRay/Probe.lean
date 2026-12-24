module
public import DCH.Unified.Merger.ColumnRay.Position
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.ColumnRay
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreTwoPhase
open FingerTree FingerTree.Code.Flow FingerTree24 FingerTree24Mut FingerTree24SplitJoin
open scoped Classical

open PerturbCmp
structure Input (s : Splitter.Mem) (v : Window) (w : Loc) (phi : ℕ) (o f : Rows) : Prop where
  tree : ColumnTree (s.reg 0) (s.reg 24) (s.reg 25) v.all phi o
  heap : s.heap = o ∪ f
  dis : o.Disjoint f
  ptr : s.reg 28 = .ptr w.cache
  cache : Shadow.Cache f w
  loc : Locator f (v.candidate w)

def probe : Splitter.Code := .seq 23 seek correct
def probeCost (v : Window) := searchFee*(1+Nat.log 2 (v.small+2))+1+(cmp.cost+25)
variable {τ : Params} {v : Window} {w : Loc} {s : Splitter.Mem} {o f : Rows} {phi : ℕ}

theorem included {h : Rows} (eq : h = o ∪ f) (dis : o.Disjoint f) :
    CertRefine.Seed.Contains f h := by
  intro i r lk
  rw [eq,Finmap.lookup_union_right (fun m => dis _ m (Finmap.mem_of_lookup_eq_some lk)),lk]

theorem probe_runs (input : Input s v w phi o f) (h : Brackets τ v w) :
    ∃ t d p, probe.Runs s t (probeCost v) s.size ∧ t.heap = s.heap ∧
      Layout d v ∧ Tree24Model p d.all phi o ∧ Positioned t d p w := by
  obtain ⟨d,p,e,root,m,l,r⟩ := unpack input.tree
  obtain ⟨H,t,_,ord,nd,sorted,_,ns,dl,levels,_⟩ := id m
  obtain ⟨raw,lo,hi⟩ := raw_result e h sorted
  have ctx : SearchCtx t o (key w) := ⟨nd,ord.symm ▸ sorted,ns,dl,levels⟩
  have pos : 0 < t.inOrder.length := by rw [ord];simp [Block.all,Block.right]
  have first : s.reg 24 = .ptr (t.inOrder[0]'pos).addr := by
    have hd : endWord false t.inOrder = s.reg 24 := by
      rw [l,ord,Block.all,Block.left];cases d.pre <;> rfl
    rw [←hd,endWord,List.head?_map,List.head?_eq_getElem?,List.getElem?_eq_getElem pos]
    rfl
  have last : s.reg 25 = .ptr (t.inOrder[t.inOrder.length-1]'(by omega)).addr := by
    have hd : endWord true t.inOrder = s.reg 25 := by
      rw [r,ord,Block.all,endWord,List.map_append,
        List.getLast?_append_of_ne_nil _ (by simp [Block.right])]
      rfl
    rw [←hd,endWord,List.getLast?_map,List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega)]
    rfl
  have near : predIdx t.inOrder (key w) + 1 ≤ v.small+2 ∨
      Nat.dist (t.inOrder.length-1) (predIdx t.inOrder (key w)) + 1 ≤ v.small+2 := by
    have len : d.all.length = v.left.length + v.right.length := by
      rw [Block.all,List.length_append,e.parts.2.2.1,e.parts.2.2.2]
    have := e.parts.2.2.1
    have right : 0 < v.right.length := by simp [Window.right]
    rw [ord];unfold Nat.dist Window.small;omega
  obtain ⟨u,go,hu,result,g0,g1,g2,g3⟩ := seek_runs ctx input.heap input.ptr input.cache
    input.dis pos first last near
  rw [ord,raw] at result
  have heap := hu.trans input.heap
  have inc := included heap input.dis
  obtain ⟨⟨row,lk,c⟩,ca⟩ := input.loc
  obtain ⟨z,fix,hz,out⟩ := correct_runs m heap e h ⟨⟨row,inc _ _ lk,c⟩,inc _ _ ca⟩
    (inc _ _ input.cache) result (g0.trans root) (g1.trans l) (g2.trans r) (g3.trans input.ptr)
  exact ⟨_,_,_,(Routine.seq_runs 23 go fix).mono le_rfl (by simp [Store.size,hu]),
    hz.trans hu,e,m,out⟩

end DCH.Unified.Merger.ColumnRay
