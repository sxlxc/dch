module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Release
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical

def forkSplit : Code := Routine.seq gReg ((releaseRoot.toRoutine rGuard).bank 4) pairedSplit

def forkCost := releaseRoot.cost + 1 + pairedCost 0

theorem pairedCost_le {h d : ℕ} (le : h ≤ d) :
    releaseRoot.cost + 1 + pairedCost h ≤ forkCost * (1+d) := by
  have h1 := Nat.mul_le_mul_left (cutPairStep.cost + 2) le
  unfold forkCost pairedCost pairCost cutPairCost
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_zero] at *
  omega

theorem Divided.card_le {xs ys : List Item} {q : ℕ} {f : Rows} {t : Mem}
    (d : Divided xs ys q f t) :
    t.size ≤ f.keys.card + 2 * (xs.length + ys.length) := by
  obtain ⟨a,b,p,z,hh,da,df,ml,mr,_⟩ := d.trees
  rw [Store.size,hh,rows_union_card df,rows_union_card da]
  have := ml.card_le
  have := mr.card_le
  omega

/-- The physical root test identifies a separator whose two children are
complete trees. No assumptions about the children below the root are needed. -/
def RootGap (heap : Rows) (p x : ℕ) : Prop :=
  ∃ row, heap.lookup p = some row ∧ row child0Field ≠ .nil ∧
    row item0Field = .ptr x ∧ row item1Field = .nil

theorem rootGap_shape {H : ℕ} {tree : NTree H} {a f : Rows} {m : Item}
    (ns : tree.NodesStored a tree.rootAddr) (nd : tree.allAddrs.Nodup)
    (hm : m ∈ tree.inOrder) (gap : RootGap (a ∪ f) tree.rootAddr m.addr) :
    ∃ (h : ℕ) (l r : NTree h), HEq tree (fork tree.rootAddr l m r) ∧ H = h+1 := by
  obtain ⟨row,hl,internal,mid,only⟩ := gap
  cases H with
  | zero =>
    obtain ⟨⟨u,hu,_,c0,_⟩,_⟩ := ns
    obtain rfl := Option.some.inj (hl.symm.trans (lookup_union_owned hu))
    exact (internal c0).elim
  | succ h =>
    obtain ⟨⟨u,hu,_,_,_,_,_,i0,i1,_⟩,_⟩ := ns
    obtain rfl := Option.some.inj (hl.symm.trans (lookup_union_owned hu))
    have its : tree.items = [m] := by
      cases e : tree.items with
      | nil => simp [e,mid,optPtr] at i0
      | cons x xs =>
        have hx : x ∈ tree.inOrder := mem_interleave_its _ _ (by simp [tree.hlen]) (by simp [e])
        have eq : m.addr = x.addr := by simpa [e,mid,optPtr] using i0
        have same := List.inj_on_of_nodup_map (f := Item.addr) (l := tree.inOrder) (List.nodup_append.mp nd).1
        have mx : m = x := same hm hx eq
        subst x
        cases xs with
        | nil => rfl
        | cons y ys => simp [e,only,optPtr] at i1
    have len := tree.hlen
    rw [its] at len
    obtain ⟨l,r,cs⟩ := List.length_eq_two.mp len
    refine ⟨h,l,r,heq_of_eq ?_,rfl⟩
    cases tree
    dsimp only at its cs; subst_vars; rfl

theorem forkSplit_runs {s : Mem} {p phi : ℕ} {m : Item} {pre suf : List Item} {a f : Rows}
    (hm : Tree24Model p (pre ++ m :: suf) phi a) (hh : s.heap = a ∪ f) (df : a.Disjoint f)
    (gp : s.reg srcRoot = .ptr p) (gm : s.reg srcItem = .ptr m.addr)
    (gap : RootGap s.heap p m.addr) :
    ∃ t q k, forkSplit.Runs s t k (f.keys.card + 2 * (pre.length + (m :: suf).length) + 1) ∧
      Divided pre (m :: suf) q f t ∧
      k + C_pot_split * q ≤ C_pot_split * phi +
        forkCost * (1 + Nat.log 2 (min pre.length (m :: suf).length + 1)) := by
  have sz := hm.card_le
  rw [List.length_append] at sz
  obtain ⟨H,tree,rfl,ord,nd,sort,keys,ns,items,levels,rfl⟩ := hm
  rw [hh] at gap
  obtain ⟨h,l,r,shape,rfl⟩ := rootGap_shape (m := m) ns nd (by rw [ord]; simp) gap
  generalize ep : tree.rootAddr = p at *
  have eq := eq_of_heq shape
  subst tree
  have io : (fork p l m r).inOrder = sequenceOf l m r := by
    simp [fork,NTree.inOrder,interleave,sequenceOf]
  have n := List.Nodup.of_map Item.addr (List.nodup_append.mp nd).1
  rw [io] at n ord items
  obtain ⟨e₁,e₂⟩ := nodup_append_mid_inj (pre2 := pre) (suf2 := suf) n (by simpa [sequenceOf] using ord)
  subst pre suf
  obtain ⟨b,g,ex,j,gl,gi,gr,gn,le⟩ := releaseRoot_exec (g := s.base.reg)
    nd keys ns items levels (by rwa [ord]) df gp
  have es : s.base = ⟨s.base.reg,a ∪ f⟩ := by rw [← hh]; rfl
  rw [← es] at ex
  obtain ⟨u,run,hu,ug,_⟩ := bankRun (releaseRoot.sound rGuard ex).1
  obtain ⟨t,q,w,tail,d,cost⟩ := pairedSplit_runs (s := u) j hu ((ug _).trans gl)
    ((ug _).trans (gi.trans gm)) ((ug _).trans gr) ((ug _).trans gn)
  have full := Routine.seq_runs gReg run tail
  refine ⟨t,q,_,full.mono le_rfl ?_,d,?_⟩
  · have st := d.card_le
    have z : releaseRoot.allocs = 0 := rfl
    simp only [z,Store.size,Store.base,hh,hu,rows_union_card df,rows_union_card j.disj] at st ⊢
    omega
  · have bound : h ≤ Nat.log 2 (min l.inOrder.length (m :: r.inOrder).length + 1) := by
      apply Nat.le_log_of_pow_le (by decide)
      have := l.inOrder_length_ge
      have := r.inOrder_length_ge
      rw [List.length_cons]; rw [pow_succ] at *; omega
    rw [min_self] at cost
    have cr : l.credit + r.credit ≤ (fork p l m r).credit := by
      simp [fork,NTree.credit]
    have := Nat.mul_le_mul_left C_pot_split cr
    have := pairedCost_le bound
    omega
