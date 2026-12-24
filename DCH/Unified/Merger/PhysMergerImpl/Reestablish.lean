module

public import DCH.Unified.Merger.PhysMergerImpl.Contact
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


open MergerBands SymbolicBridgeSearch PointerBridgeSearch

def reestablish :=
  Banks.join applyShortcutsRoutine (Banks.join dual ptrBridgeSearchRoutine rOut)
    (Banks.right (Color.R+Color.R) PtrRegs rOut)

/-- Execute the edit, both prepared splitter probes, then search over
the preserved base. No splitter or search positions are stored as ranks. -/
theorem reestablish_runs {a b base f : Rows 10} {side : Bool} {x y : Fin Color.R → Word}
    {ps qs : List Point} {r l r' l' : SymShortcut} {xs ys : List Item}
    {c : ProtectedColoring (values xs).length} {d : ProtectedColoring (values ys).length}
    {p q fee charge : ℕ}
    {e : Update.Edit} {s : Store ApplyRegs 10} {pool : Finset Point} {query : Update.Query}
    {z : Fin PtrRegs → Word} (edit : e.Ready pool s) (heap : e.heap s.heap = a ∪ f ∪ b)
    (ready : Repair.Ready query pool ⟨z,f⟩)
    (ab : a.Disjoint b) (bf : b.Disjoint f) (inc : Seed.Contains base f)
    (one : Input ⟨x,a ∪ f⟩ base f side ps r l xs c p fee)
    (two : Input ⟨y,b ∪ f⟩ base f (!side) qs r' l' ys d q charge)
    (da : Seed.Payloads base side ps xs) (db : Seed.Payloads base (!side) qs ys)
    (ca : Probe.Colors side ps r l c) (cb : Probe.Colors (!side) qs r' l' d) :
    ∃ (u v : Color.State) (h k : Rows 10) (m n w : ℕ) (t : Store PtrRegs 10) (ans : SearchResult)
        (post : Fin ApplyRegs → Word),
      let initial := Banks.store s.reg (Banks.store (Banks.store x y s.heap).reg z s.heap).reg s.heap
      let result := Banks.store post (Banks.store (Banks.store u.reg v.reg v.heap).reg t.reg t.heap).reg t.heap
      reestablish.Runs initial result (applyLinearConst*(e.patch.length+1)+1+(w+1+ticks ans))
        (max s.size
        (f.keys.card + b.keys.card + physSplitter.C*(1+ps.length) + physSplitter.C*(1+qs.length))) ∧
      t.heap = v.heap ∧ Hit query t ans ∧
      (∀ᶠ z in levels, Update.Applied e s.heap (a ∪ f ∪ b) z ∧ Update.Contact query ans z) ∧
      v.heap = k ∪ (f ∪ h) ∧ k.Disjoint (f ∪ h) ∧ h.Disjoint f ∧
      Probe.Partition (values xs) c
        (Store.base (R:=32) (K:=MarkRegs) ⟨u.reg,v.heap⟩) (f ∪ k) m ∧
      Probe.Partition (values ys) d (v.base (R:=32) (K:=MarkRegs)) (f ∪ h) n ∧
      TreeBill (p+q) (m+n) w ((fee+2)+(charge+2)+1) := by
  obtain ⟨mid,apply,eq,sound⟩ := applyShortcutsRoutine_sound pool s e.patch e.c0 e.c1 e.c2
    e.retired e.hdr edit.points edit.candidates edit.first edit.old edit.header edit.left
    edit.mid edit.right edit.rows edit.unique edit.owns edit.dis edit.away edit.outside edit.bound
  change mid.heap = e.heap s.heap at eq
  rw [heap] at eq
  obtain ⟨u,v,h,k,m,n,w,go,hv,kd,hf,first,second,paid⟩ := dual_runs ab bf inc one two da db ca cb
  have inc' : Seed.Contains f v.heap := by
    rw [hv]
    intro i row lk
    exact under kd ((Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk)).trans lk)
  obtain ⟨t,ans,search,ht,hit⟩ := hit_runs (extend_ready ready inc')
  have next := Banks.runs (b:=z) rOut go search
  have small : (⟨z,v.heap⟩ : Store PtrRegs 10).size ≤
      f.keys.card + b.keys.card + physSplitter.C*(1+ps.length) + physSplitter.C*(1+qs.length) :=
    go.output_size
  rw [max_eq_left small] at next
  rw [← eq] at next
  have trace := Banks.runs (b:=(Banks.store (Banks.store x y s.heap).reg z s.heap).reg)
    (Banks.right (Color.R+Color.R) PtrRegs rOut) apply next
  refine ⟨u,v,h,k,m,n,w,t,ans,mid.reg,trace,ht,hit,?_,hv,kd,hf,first,second,paid⟩
  rw [eq] at sound
  exact sound.and hit.geometry

end Phase

end DCH.Unified.Merger.PhysMergerImpl
