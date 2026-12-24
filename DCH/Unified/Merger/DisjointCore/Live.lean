module
public import DCH.Unified.Merger.DisjointCore.HitIndex
public import DCH.Unified.Merger.DisjointCore.Draft
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open DisjointCoreFront
open TieBookWrapper (volume)
variable {d e : Directory} {r : ℕ} {I : Inputs} {H : Finset Point} {u : Point → ℕ} {k : ℕ}
  {h g f : Heap} {x : Data} {tab : IncidentTable}

structure LiveGraph (x : Data) (r : ℕ) (h g : Heap) (tab : IncidentTable) : Prop where
  graph : Graph x r h
  placed : Placement h g x.all.toFinset tab
  owners : ∀ v ∈ x.all, OwnerSlots x v (tab v)
  origins : Origins.Exact x tab
  hits : HitIndex x tab

def Data.liveIds (x : Data) (r : ℕ) (tab : IncidentTable) :=
  x.ids r ++ x.all.map (fun v => (tab v).addr)

theorem LiveGraph.cover (a : LiveGraph x r h g tab) : g.keys = (x.liveIds r tab).toFinset := by
  rw [a.placed.keys,a.graph.cover,Data.liveIds,List.toFinset_append,incidentIds]
  ext i; simp [List.mem_map]

theorem LiveGraph.indexed (a : LiveGraph x r h g tab) {v : Loc} (m : v ∈ x.all)
    {p : Heap} (sp : Split p g f) : IndexedLoc p v (tab v) := by
  obtain ⟨⟨_,lk,q,w⟩,rd⟩ := a.placed.indexed a.graph m (List.mem_toFinset.mpr m)
  exact ⟨⟨_,sp.read lk,q,w⟩,sp.read rd⟩

structure CoreRep (d : Directory) (root : ℕ) (I : Inputs) (H : Finset Point)
    (u : Point → ℕ) (phi : ℕ) (owned : Rows 10) : Prop where
  layout : ∃ x h tab, LiveGraph x root h owned tab ∧ Logical x I H u ∧ Bases d I x owned ∧
    phi = charge I x

namespace CoreRep
variable (rep : CoreRep d r I H u k g)
include rep

theorem root_mem : r ∈ g.keys := by
  obtain ⟨_,_,_,a,_⟩ := rep.layout
  exact Finmap.mem_keys.mpr (a.placed.old (Finmap.mem_of_lookup_eq_some a.graph.header))

theorem room : g.keys.card + volume I ≤ C_core * volume I := by
  obtain ⟨x,h,_,a,l,_⟩ := rep.layout
  have sz := a.graph.incident_space l
  rw [a.placed.size]
  have bound := List.toFinset_card_le (l:=x.all)
  have n := l.size
  omega

theorem live_space : g.keys.card ≤ C_core * volume I := (Nat.le_add_right ..).trans rep.room

theorem base_disjoint :
    (∀ p ∈ I.points, d.base p ∉ g.keys) ∧ Set.InjOn d.base (↑I.points : Set Point) := by
  obtain ⟨_,_,_,_,_,dir,_⟩ := rep.layout
  exact ⟨dir.outside,dir.inj⟩

theorem locator_base : ∀ p ∈ I.visible, ∃ row, g.lookup (u p) = some row ∧
    row 0 = .ptr (d.base p) ∧ row 4 = TieBookWrapper.bit (Tie.leader I H p) := by
  obtain ⟨x,h,t,a,l,dir,cost⟩ := rep.layout
  have old : DraftRep d r I H u k h := ⟨x,a.graph,l,⟨fun p m n => dir.outside p m
    (Finmap.mem_keys.mpr (a.placed.old (Finmap.mem_keys.mp n))),dir.inj,dir.realBase⟩,cost⟩
  intro p m
  obtain ⟨v,n,_,e⟩ := l.names p m
  obtain ⟨row,lk,j,b⟩ := old.locator_base p m
  rw [← e] at lk ⊢
  exact ⟨_,a.placed.loc _ (List.mem_toFinset.mpr (inAll n)) _ lk,j,b⟩

end CoreRep
end DCH.Unified.Merger.DisjointCore
