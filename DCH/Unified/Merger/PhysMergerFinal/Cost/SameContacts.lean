module
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Install
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Patched
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp Filter MergerBands
open TaggedLane PointerBridgeSearch TaggedBridgeSearch
open CertRefine.Seed (Contains)
open scoped Classical

variable {h : Heap} {i j : ℕ} {d : Bool} {τ : PerturbCmp.Params}
open Set
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

open DisjointCoreBack LocalSearch
open MergerReplace.Search (model atAddr node)
variable {A : Inputs} {g : Heap} {e : Point} {vs rest l r : List Loc}
  {F : Fence} {links : Links} {v : Loc} {y : Word}
open SymbolicBridgeSearch
open GuardWindowBridge Schedule
variable {S T : Finset Point} {L R : List Loc} {a c : Links} {Z : SymSep}
variable {x : Data} {pool : Finset Point} {item : Event} {u : Loc} {d' : Bool}

theorem contact_of_solved {ans : SearchResult}
    (sol : Ticket.Solved item ans τ)
    (eq : item.query = ask l r a c Z i)
    (chain : BaseChain (vals l τ).toFinset (vals l τ))
    (other : BaseChain (vals r τ).toFinset (vals r τ))
    (lo : ∀ v ∈ l, (v.eval τ).1 < Z.evalX τ)
    (hi : ∀ v ∈ r, Z.evalX τ < (v.eval τ).1)
    {p q : Point} {s : ℝ}
    (hit : BridgeContacts (vals l τ).toFinset (vals r τ).toFinset p q s)
    (triple : NoThreeCollinear ((vals l τ).toFinset ∪ (vals r τ).toFinset : Finset Point)) :
    ∃ v ∈ l, ∃ w ∈ r, contacts item = some (v.node,w.node) ∧ v.eval τ = p ∧ w.eval τ = q := by
  have west : ∀ x ∈ (vals l τ).toFinset, x.1 < Z.evalX τ := by simpa [vals] using lo
  have east : ∀ x ∈ (vals r τ).toFinset, Z.evalX τ < x.1 := by simpa [vals] using hi
  obtain ⟨j,hj,ej⟩ := chain.search.all p ((chain.vertices p).mp ((chain.inputs p).mpr hit.mem_left))
  obtain ⟨k,hk,ek⟩ := other.search.all q ((other.vertices q).mp ((other.inputs q).mpr hit.mem_right))
  have exact_ : BridgeContacts (vals l τ).toFinset (vals r τ).toFinset
      (chain.search.node j).point (other.search.node k).point s := by rwa [ej,ek]
  have st : item.query.start.Valid item.query.A.length item.query.B.length j k := by
    simp only [BaseChain.search,vals,List.length_map] at hj hk
    rw [eq]
    simp [ask,model,SearchPosition.Valid,Window.Inside]
    omega
  have exit := (sol.geometry chain.search other.search (by rw [eq];exact align chain)
    (by rw [eq];exact align other) (by rw [eq];exact west) (by rw [eq];exact east) sol.den exact_ st).2
  have same := hit.eq_of_noThree exit (fun _ m _ n => (west _ m).trans (east _ n))
    (Finset.Subset.refl _) triple
  have lb := sol.left
  have rb := sol.right
  rw [eq] at lb rb same
  simp [ask,model] at lb rb
  refine ⟨_,List.getElem_mem lb,_,List.getElem_mem rb,?_,?_⟩
  · rw [sol.pair,eq];simp [ask,atAddr,lb,rb]
  simpa [ask,model,node,lb,rb,Loc.eval] using same

theorem same_contacts {item' : Event} {a' c' : Links} {ans ans' : SearchResult}
    (sol : Ticket.Solved item ans τ) (sol' : Ticket.Solved item' ans' τ)
    (eq : item.query = ask l r a c Z i)
    (eq' : item'.query = ask l r a' c' Z i)
    (chain : BaseChain (vals l τ).toFinset (vals l τ))
    (other : BaseChain (vals r τ).toFinset (vals r τ))
    (nl : l ≠ []) (nr : r ≠ [])
    (lo : ∀ v ∈ l, (v.eval τ).1 < Z.evalX τ)
    (hi : ∀ v ∈ r, Z.evalX τ < (v.eval τ).1)
    (triple : NoThreeCollinear ((vals l τ).toFinset ∪ (vals r τ).toFinset : Finset Point)) :
    contacts item' = contacts item := by
  have u : (vals l τ).toFinset.Nonempty := by
    obtain ⟨v,m⟩ := List.exists_mem_of_ne_nil l nl
    exact ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem (f:=Loc.eval τ) m)⟩
  have v : (vals r τ).toFinset.Nonempty := by
    obtain ⟨v,m⟩ := List.exists_mem_of_ne_nil r nr
    exact ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem (f:=Loc.eval τ) m)⟩
  have west : ∀ x ∈ (vals l τ).toFinset, x.1 < Z.evalX τ := by simpa [vals] using lo
  have east : ∀ x ∈ (vals r τ).toFinset, Z.evalX τ < x.1 := by simpa [vals] using hi
  obtain ⟨p,q,t,hit⟩ := exists_separated_bridge u v (fun x m y n => (west _ m).trans (east _ n))
  obtain ⟨a,ma,b,mb,old,l,r⟩ := contact_of_solved sol eq chain other lo hi hit triple
  obtain ⟨z,mz,w,mw,new_,s,t⟩ := contact_of_solved sol' eq' chain other lo hi hit triple
  obtain rfl := List.inj_on_of_nodup_map
    (chain.increasing.imp (fun h e => h.ne (congrArg Prod.fst e))) ma mz (l.trans s.symm)
  obtain rfl := List.inj_on_of_nodup_map
    (other.increasing.imp (fun h e => h.ne (congrArg Prod.fst e))) mb mw (r.trans t.symm)
  exact new_.trans old.symm

end DCH.Unified.Merger.PhysMergerFinal.Start.Bridge
