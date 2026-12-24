module
public import DCH.Unified.Merger.DisjointCore.Budget
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open SplitterFast (fastSplitter)
open FingerTree24Mut (Item)
open CertRefine.SplitterIO (allBoth)

def buildTree : Routine 32 10 := .seq 27 fastSplitter.ofList fastSplitter.close

private theorem scale_fee {m n k q p c r w : ℕ} (a : k+p ≤ c*(1+n)) (b : q ≤ p)
    (e : m = n) (pos : 1 ≤ r) :
    k+1+42+(r*q+w*m) ≤ (r*c+43+w)*(1+n) := by
  have h := Nat.mul_le_mul_left r (show k+q ≤ c*(1+n) by omega)
  rw [Nat.mul_add r,← Nat.mul_assoc] at h
  have le := Nat.mul_le_mul_right k pos
  rw [Nat.one_mul] at le
  rw [e,Nat.add_mul,Nat.add_mul (r*c),Nat.mul_add w]
  omega

theorem build_fee {m n k q p : ℕ} (a : k+p ≤ fastSplitter.C*(1+n)) (b : q ≤ p) (e : m = n) :
    k+1+42+(rate_sp*q+I_walk*m) ≤ treeRate*(1+n) :=
  (scale_fee (w:=I_walk) a b e rate_sp_pos).trans (Nat.mul_le_mul_right _ treeRate_le)

/-- Consume a private item packet. Both the creation cost and the future
inner walk are paid here. The empty case leaves no handle allocation. -/
theorem buildTree_runs {s : Store 32 10} {xs : List Item} {f : Heap}
    (pkt : Splitter.Packet f xs s.heap) (head : s.reg 31 = Splitter.firstPtr xs)
    (ord : (xs.map Item.key).Pairwise (· < ·)) :
    ∃ t q h w, buildTree.Runs s t w (f.keys.card+2*xs.length+2) ∧
      t.heap = h ∪ f ∧ h.Disjoint f ∧
      fastSplitter.closed (t.reg 0) (Splitter.values xs) (allBoth _) q h ∧
      w + (rate_sp*q + I_walk*xs.length) ≤ treeRate*(1+xs.length) := by
  obtain ⟨u,p,a,k,one,hu,sep,openTree,paid⟩ := fastSplitter.ofList_fast_runs pkt head ord
  obtain ⟨t,q,h,two,ht,dis,done_,drop,_⟩ := fastSplitter.close_constant openTree hu sep
  have sz := one.output_size
  exact ⟨t,_,_,_,(Routine.seq_runs 27 one two).mono le_rfl (by omega),ht,dis,done_,
    build_fee (paid.trans (Nat.mul_le_mul_right _ fastSplitter.build_le)) drop rfl⟩

def SiteData.install (s : SiteData) (w : Word) (p : ℕ) (a : Heap) : SiteData :=
  {s with handle := w, splitterPhi := p, storage := a}

theorem install_runs (z : SiteData) {s : Store 32 10} {xs : List Item} {f : Heap}
    (pkt : Splitter.Packet f xs s.heap) (head : s.reg 31 = Splitter.firstPtr xs)
    (ord : (xs.map Item.key).Pairwise (· < ·)) (es : Splitter.values xs = z.entries)
    (len : xs.length = z.inner.length) :
    ∃ (t : Store 32 10), ∃ q h w, let y := z.install (t.reg 0) q h
      buildTree.Runs s t w (f.keys.card+2*z.inner.length+2) ∧ t.heap = h ∪ f ∧ h.Disjoint f ∧
      fastSplitter.closed y.handle y.entries (allBoth _) y.splitterPhi y.storage ∧
      tree.owns y.handle y.storage ∧ w + siteReserve y ≤ treeRate*(1+z.inner.length) := by
  obtain ⟨t,q,h,w,run,out,sep,stored,paid⟩ := buildTree_runs pkt head ord
  rw [len] at run paid
  rw [es] at stored
  exact ⟨t,q,h,w,run,out,sep,stored,⟨_,_,_,stored⟩,paid⟩

/-- A closed handle may immediately be retired without leaving either
the packet or a header behind. -/
theorem buildTree_reclaim_runs {s : Store 32 10} {xs : List Item} {f : Heap}
    (pkt : Splitter.Packet f xs s.heap) (head : s.reg 31 = Splitter.firstPtr xs)
    (ord : (xs.map Item.key).Pairwise (· < ·)) :
    ∃ t, (Routine.seq 27 buildTree fastSplitter.reclaim).Runs s t
      (treeRate*(1+xs.length)+1+fastSplitter.C*(1+(2*xs.length+2)))
      (f.keys.card+2*xs.length+2) ∧ t.heap = f := by
  obtain ⟨u,q,h,w,one,heap,sep,rep,paid⟩ := buildTree_runs pkt head ord
  obtain ⟨t,two,out⟩ := fastSplitter.reclaim_runs u rep heap sep
  have sz := one.output_size
  have card : h.keys.card ≤ 2*xs.length+2 := by
    rw [Store.size,heap,rows_union_card sep] at sz
    omega
  have le := Nat.mul_le_mul_left fastSplitter.C (Nat.add_le_add_left card 1)
  exact ⟨_,(Routine.seq_runs 27 one two).mono (Nat.add_le_add
    (Nat.add_le_add_right ((Nat.le_add_right ..).trans paid) _) le) (max_le le_rfl sz),out⟩

end DCH.Unified.Merger.DisjointCore
