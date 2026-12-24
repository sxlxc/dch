module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPatchPorts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace OwnerPatch
open GraphRows SpineCore.Init SpineCore.Init.Cross
open TieBookWrapper (Row)
variable {x : Data} {root i : ℕ} {h g k : Heap} {tab : IncidentTable}
  {v : Saved} {dest : Map} {r : Row} {w : SpineBack.Window} {I : Inputs} {G : Finset Point}

open PinCourse
open Start.Ticket (caption)
variable {base : Heap}

def carried (v : Saved) (p : Key) (high : Bool) :=
  if high then v (caption p.2 2) else v (caption p.2 3)

def Resumes (x : Data) (tab : IncidentTable) (h : Heap) (ns : List SiteData) (v : Saved) (dest : Map) :=
  ∀ o ∈ owners x, ∀ high, (∀ z ∈ ns, target tab high z ≠ some o.addr) →
    (∀ z ∈ ns, target tab (!high) z ≠ some o.addr) →
    let word := pick tab high o.addr .nil (spine x)
    (∀ p, enabled v p → dest p = o.addr → carried v p high = word) ∧
    ((∀ p, enabled v p → dest p ≠ o.addr) →
      ∃ r, h.lookup o.addr = some r ∧ r (field high) = word)

structure Plan (x : Data) (tab : IncidentTable) (h : Heap) (ns : List SiteData) (v : Saved) : Prop where
  tokens : Tokens v
  active : ∃ dest, Ready h v dest ∧ Lands x v dest ∧ Consistent v dest ∧ Resumes x tab h ns v dest

theorem Ready.pins (a : Ready h v dest) (b : PinsOnly x h k) : Ready k v dest := by
  refine ⟨?_,fun p e => Finmap.mem_keys.mp (b.keys.symm ▸ Finmap.mem_keys.mpr (a.live p e)),a.clear⟩
  have fetch {i r} (m : h.lookup i = some r) :
      ∃ s, k.lookup i = some s ∧ ∀ j : Fin 10, j ≠ 8 → s j = r j := by
    have live := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some m)
    rw [← b.keys,Finmap.mem_keys] at live
    obtain ⟨s,rd⟩ := Finmap.mem_iff.mp live
    obtain ⟨_,lk,eq⟩ := b.same _ _ rd
    cases Option.some.inj (m.symm.trans lk)
    exact ⟨_,rd,fun j ne => (eq j ne).symm⟩
  intro p e
  obtain ⟨_,_,_,_,addr,lk,tab,rd,hit⟩ := a.path _ e
  obtain ⟨_,l,one⟩ := fetch lk
  obtain ⟨_,r,two⟩ := fetch rd
  exact ⟨_,_,_,_,addr,l,(one 6 (by decide)).trans tab,r,(two 2 (by decide)).trans hit⟩

theorem Resumes.frame {ns : List SiteData} (a : Resumes x tab h ns v dest)
    (nd : x.bodyIds.Nodup) (both : PinsOnly x h k) (effect : Effect k g v dest keys) :
    OwnerFrame x tab g ns := by
  intro o m d miss other
  obtain ⟨old,stay⟩ := a o m d miss other
  by_cases e : hit v dest keys o.addr
  · obtain ⟨p,_,en,eq,_,_,_,rd,l,u,_⟩ := effect.wrote _ e
    refine ⟨_,rd,Eq.trans ?_ (old p en eq)⟩
    cases d
    · exact u
    exact l
  obtain ⟨_,lk,ptr⟩ := stay (fun p en eq => e ⟨p,mem p,en,eq⟩)
  exact ⟨_,(effect.off _ e).trans ((owner_stable nd both m).trans lk),ptr⟩

end OwnerPatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
