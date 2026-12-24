module

public import DCH.Unified.Merger.PhysMergerImpl.Positions
public import DCH.Unified.Merger.PhysMergerImpl.Sweep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Link
open PointerBridgeSearch
open SymbolicBridgeSearch (SymSearchChain)

open MergerReplace.Search (atAddr model)

variable {ls rs : List ℕ} {us vs : List TaggedPoint} {xs : List Point}
    {v : ℕ} {x : TaggedPoint} {j : Links} {h f : Rows 10} {s : Mem}

/-- The old list is cut at one non-padding node. All targets besides this node
survive, including bypass targets across the cut. Fresh bypass slots are nil. -/
theorem restore_runs (tag : Tag)
    (chain : Bypass.Chain h (us ++ x :: vs) (ls ++ v :: rs))
    (stored : PtrChainStored h (atAddr (ls ++ v :: rs)) (model (us ++ x :: vs)) j)
    (clear : Clear (model (us ++ x :: vs)) j us.length)
    (left : ls.length = us.length) (before : 0 < us.length) (after : 0 < vs.length)
    (heap : s.heap = h ∪ f) (sep : h.Disjoint f) (cur : s.reg 0 = .ptr v)
    {d : Directory} {ads : List ℕ}
    (base : ∀ q ∈ xs, ∃ row, f.lookup (d.base q) = some row ∧
      row 0 = .scalar q.1 ∧ row 1 = .scalar q.2)
    (pkt : Packet10 d f (s.reg 1) xs ads) :
    ∃ t g bs, (splice tag).Runs s t (25*xs.length+13) (s.size+xs.length) ∧
      t.reg 9 = s.reg 9 ∧ t.heap = g ∪ f ∧ g.Disjoint f ∧ v ∉ t.heap ∧
      Bypass.Chain g (us ++ xs.map (fun p => TaggedPoint.mk p tag) ++ vs) (ls ++ bs ++ rs) ∧
      bs.length = xs.length ∧ (∀ a ∈ bs, a ∉ h) ∧
      PtrChainStored g (atAddr (ls ++ bs ++ rs))
        (model (us ++ xs.map (fun p => TaggedPoint.mk p tag) ++ vs)) (relink us.length xs.length j) := by
  have inside : us.length+1 < (model (us ++ x :: vs)).length := by simp [model];omega
  have hit : atAddr (ls ++ v :: rs) us.length = v := by
    rw [atAddr,List.getElem?_append_right left.le,← left,Nat.sub_self]
    rfl
  obtain ⟨t,g,bs,run,root,out,dis,z,gone⟩ :=
    splice_runs tag stored before inside heap sep (by rw [hit]; exact cur) base pkt
  have link := z
  unfold Spliced at link
  rw [hit] at link gone
  obtain ⟨nd,keys⟩ := newKeys chain.keys chain.nd link.fresh link.nd
  let D := model (us ++ xs.map (fun p => TaggedPoint.mk p tag) ++ vs)
  have size : D.length = (model (us ++ x :: vs)).length - 1 + xs.length := by
    simp [D,model];omega
  have len : (ls ++ bs ++ rs).length = (us ++ xs.map (fun p => TaggedPoint.mk p tag) ++ vs).length := by
    have len := chain.len
    simp only [List.length_append,List.length_cons,List.length_map,link.len] at len ⊢
    omega
  obtain ⟨sp,directed⟩ := transport (b:=atAddr (ls ++ bs ++ rs)) stored.toLayout clear
    inside.le size (fun k _ keep => correspondence left link.len rfl k keep)
  have layout : Layout (atAddr (ls ++ bs ++ rs)) D (relink us.length xs.length j) :=
    ⟨addr_inj nd len,fun _ _ => rfl,fun _ _ => rfl,directed⟩
  have cert := z.stored stored before inside sp layout (aligns left link.len rfl)
  exact ⟨t,g,bs,run,root,out,dis,gone,
    chain_of_stored (link.keys.trans keys) nd len cert,link.len,link.fresh,cert⟩

end Link

end DCH.Unified.Merger.PhysMergerImpl
