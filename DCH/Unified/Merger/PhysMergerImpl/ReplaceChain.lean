module

public import DCH.Unified.Merger.PhysMergerImpl.Padded
public import DCH.Unified.Merger.PhysMergerImpl.Reciprocal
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


open MergerInit (source)
open MergerReplace.Search (atAddr model)

/-- Both reciprocal links are removed before releasing the victim. -/
def replaceChain (side : Bool) : CertRefine.Program :=
  .seq 8 ((unhook false).toRoutine 8) (.seq 8 ((unhook true).toRoutine 8) (splice (Seed.label side)))

variable {I : Inputs} {side : Bool} {p : Point} {L : List Point}

theorem replaceChain_runs {s : Mem} {h f : Rows 10} {ls rs : List ℕ} {v : ℕ}
    {us vs : List TaggedPoint} {d : Directory} {ads : List ℕ}
    (before : 0 < us.length) (after : 0 < vs.length)
    (old : source I side = us ++ ⟨p,Seed.label side⟩ :: vs)
    (new : source (I.replace side p L) side =
      us ++ L.map (fun q => TaggedPoint.mk q (Seed.label side)) ++ vs)
    (chain : Bypass.Paired h (source I side) (ls ++ v :: rs))
    (left : ls.length = us.length) (heap : s.heap = h ∪ f) (sep : h.Disjoint f)
    (cur : s.reg 0 = .ptr v) (base : DirStored10 d f (I.points ∪ L.toFinset))
    (pkt : Packet10 d f (s.reg 1) L ads) :
    ∃ t g bs, (replaceChain side).Runs s t (25*L.length+27) (s.size+L.length) ∧
      t.reg 9 = s.reg 9 ∧ t.heap = g ∪ f ∧ g.Disjoint f ∧ v ∉ t.heap ∧
      Bypass.Paired g (source (I.replace side p L) side) (ls ++ bs ++ rs) ∧
      bs.length = L.length ∧ (∀ a ∈ bs, a ∉ h) := by
  obtain ⟨j,hc,pair⟩ := chain.arcs
  have hi : us.length < (model (source I side)).length := by simp [model,old]
  have hit : atAddr (ls ++ v :: rs) us.length = v := by
    rw [atAddr,List.getElem?_append_right left.le,← left,Nat.sub_self]
    rfl
  have ptr : s.reg 0 = .ptr (atAddr (ls ++ v :: rs) us.length) := by rw [hit,cur]
  obtain ⟨u,l,one,a,b,c,hu,du,kl,hl⟩ := unhook_runs false hc hi heap sep ptr
  obtain ⟨w,r,two,e,z,k,hw,dw,kr,hr⟩ := unhook_runs true hl hi hu du (a.trans ptr)
  have keys := kr.trans kl
  have cleared := detached_clear hc.toLayout pair hi
  have prior := chain_of_stored (keys.trans chain.keys) chain.nd chain.len hr
  obtain ⟨t,g,bs,go,root,out,dis,gone,live,len,fresh,stored⟩ :=
    padded_runs before after old new prior hr cleared left hw dw (e.trans (a.trans cur)) base
      (by rw [z,b];exact pkt)
  have sz := one.output_size
  have sw := two.output_size
  refine ⟨t,g,bs,(Routine.seq_runs 8 one (Routine.seq_runs 8 two go)).mono
    (by omega) (by omega),root.trans (k.trans c),out,dis,gone,⟨live,_,stored,?_⟩,len,?_⟩
  · apply relink_reciprocal (D:=model (source (I.replace side p L) side)) hc.toLayout pair hi
    simp [model,new,old];omega
  intro x m mem
  apply fresh x m
  rw [← Finmap.mem_keys,keys]
  exact Finmap.mem_keys.mpr mem

end Link

end DCH.Unified.Merger.PhysMergerImpl
