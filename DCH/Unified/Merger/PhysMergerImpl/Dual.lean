module

public import DCH.Unified.Merger.PhysMergerImpl.ProbeFrame
public import DCH.Unified.Merger.MergerBands.Banks
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Phase
open SymbolicApply SplitterIO MergerCharges
open Splitter (physSplitter values firstPtr)
open FingerTree24Mut (Item)
open FingerTree24SplitJoin (Rep)
open Color (port)


open MergerBands

def dual := Banks.join probe probe (port 27)

private theorem jointFee {p q u v w z b a : ℕ} (x : TreeBill p u w a) (y : TreeBill q v z b) :
    TreeBill (p+q) (u+v) (w+1+z) (a+b+1) := by
  have sum := x.parallel y
  unfold TreeBill at *
  omega

/-- Process two disjoint segments in opposite orientations. Both sets of
line pointers and vertex payloads can read the same base records. The
first result is framed through the second allocation and release trace. -/
theorem dual_runs {a b base f : Rows 10} {side : Bool} {x y : Fin Color.R → Word}
    {ps qs : List Point} {r l r' l' : SymShortcut} {xs ys : List Item}
    {c : ProtectedColoring (values xs).length} {d : ProtectedColoring (values ys).length}
    {p q fee charge : ℕ}
    (ab : a.Disjoint b) (bf : b.Disjoint f) (inc : Seed.Contains base f)
    (one : Input ⟨x,a ∪ f⟩ base f side ps r l xs c p fee)
    (two : Input ⟨y,b ∪ f⟩ base f (!side) qs r' l' ys d q charge)
    (da : Seed.Payloads base side ps xs) (db : Seed.Payloads base (!side) qs ys)
    (ca : Probe.Colors side ps r l c) (cb : Probe.Colors (!side) qs r' l' d) :
    ∃ (u v : Color.State) (h k : Rows 10) (m n w : ℕ),
      dual.Runs (Banks.store x y (a ∪ f ∪ b)) (Banks.store u.reg v.reg v.heap) w
        (f.keys.card + b.keys.card + physSplitter.C*(1+ps.length) + physSplitter.C*(1+qs.length)) ∧
      v.heap = k ∪ (f ∪ h) ∧ k.Disjoint (f ∪ h) ∧ h.Disjoint f ∧
      Probe.Partition (values xs) c
        (Store.base (R:=32) (K:=MarkRegs) ⟨u.reg,v.heap⟩) (f ∪ k) m ∧
      Probe.Partition (values ys) d (v.base (R:=32) (K:=MarkRegs)) (f ∪ h) n ∧
      TreeBill (p+q) (m+n) w ((fee+2)+(charge+2)+1) := by
  have more (g : Rows 10) : Seed.Contains base (f ∪ g) := fun i z lk =>
    (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some (inc i z lk))).trans (inc i z lk)
  obtain ⟨u,m,j,go,out,price⟩ := probe_runs
    (one.extend (rows_disjoint_union_left.mpr ⟨ab,rows_disjoint_comm bf⟩)) da (more b) ca
  obtain ⟨h,hu,hdis,reframe⟩ := isolate (s:=u) out
  obtain ⟨hf,hb⟩ := rows_disjoint_union_right.mp hdis
  have equal : u.heap = b ∪ f ∪ h := by
    rw [hu,rows_union_comm hdis,rows_union_comm (rows_disjoint_comm bf)]
  obtain ⟨v,n,i,run,reply,bill⟩ := probe_runs
    (two.extend (rows_disjoint_comm (rows_disjoint_union_right.mpr ⟨hb,hf⟩))) db (more h) cb
  obtain ⟨k,hv,kdis,_⟩ := isolate (s:=v) reply
  have run' : probe.Runs ⟨y,u.heap⟩ v i ((f ∪ h).keys.card+physSplitter.C*(1+qs.length)) := by rw [equal];exact run
  have trace := Banks.runs (b:=y) (port 27) go run'
  have bnd := go.output_size
  rw [Store.size,hu,rows_union_card hdis] at bnd
  rw [rows_union_card (rows_disjoint_comm bf)] at bnd trace
  rw [rows_union_card (rows_disjoint_comm hf)] at trace
  have hk := rows_disjoint_comm (rows_disjoint_union_right.mp kdis).2
  refine ⟨u,v,h,k,m,n,_,trace.mono le_rfl (by omega),hv,kdis,hf,?_,reply,jointFee price bill⟩
  have order : v.heap = h ∪ (f ∪ k) := by
    rw [hv,rows_union_comm kdis,rows_union_comm (rows_disjoint_comm hf),rows_union_assoc]
  rw [order]
  exact reframe _ (rows_disjoint_union_right.mpr ⟨hf,hk⟩)

end Phase

end DCH.Unified.Merger.PhysMergerImpl
