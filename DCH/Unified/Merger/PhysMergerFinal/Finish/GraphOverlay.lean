module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GraphAssembly
public import DCH.Unified.Merger.SpineCore.Locators
import Mathlib.Tactic

/-! Read back the unmasked graph from the physical heap, discarding only the designated ports. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp
open TieBookWrapper (Heap Row Split emptySep)
open DisjointCoreCreate
open SymbolicCreate (HeapSub)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace GraphRows
variable {x : Data} {root : ℕ} {h g k : Heap} {i : ℕ} {b d : Bool}
  {z : SiteData} {s : List SiteData} {r : Row} {ns : List ℕ}

open SpineCore
variable {tab : IncidentTable} {a : ℕ} {j : Fin 10} {v : Loc}

def mapped (g : Heap) (is : List ℕ) (f : ℕ → Row → Row) : Heap :=
  is.foldr (fun i h => h.insert i (f i ((g.lookup i).getD fun _ => .nil))) ∅

theorem mapped_keys (g : Heap) (is : List ℕ) (f : ℕ → Row → Row) :
    (mapped g is f).keys = is.toFinset := by
  induction is with
  | nil => simp [mapped]
  | cons i is ih =>
    change ((mapped g is f).insert i _).keys = _
    ext j
    simp only [Finmap.mem_keys,Finmap.mem_insert,List.mem_toFinset,List.mem_cons]
    rw [←Finmap.mem_keys,ih,List.mem_toFinset]

theorem mapped_read (f : ℕ → Row → Row) (m : i ∈ ns) (lk : g.lookup i = some r) :
    (mapped g ns f).lookup i = some (f i r) := by
  induction ns with
  | nil => contradiction
  | cons k ks ih =>
    change ((mapped g ks f).insert k _).lookup i = _
    by_cases eq : i = k
    · subst k
      simp [lk]
    simpa [eq] using ih ((List.mem_cons.mp m).resolve_left eq)

def port (x : Data) (i : ℕ) (j : Fin 10) :=
  ∃ p ∈ schedule x, p.addr = i ∧ (j = p.a ∨ j = p.b)

theorem port.mem (m : port x i j) : i ∈ Extract.area x := by
  obtain ⟨p,n,rfl,_⟩ := m
  simp only [schedule,List.mem_append,List.not_mem_nil,or_false] at n
  rcases n with n|n|n|n|n|n <;> exact Extract.job_area _ _ n

theorem port.high (m : port x i j) : 6 ≤ j.val := by
  obtain ⟨p,n,rfl,eq⟩ := m
  suffices ∀ b d, p ∈ (jobs x b d).map d.patch → 6 ≤ j.val by
    simp only [schedule,List.mem_append,List.not_mem_nil,or_false] at n
    rcases n with n|n|n|n|n|n <;> exact this _ _ n
  intro b d e
  obtain ⟨⟨a,y⟩,_,rfl⟩ := List.mem_map.mp e
  cases d <;> cases y <;> rcases eq with rfl|rfl <;> simp only [Phase.patch] <;> decide

theorem area_body (m : i ∈ Extract.area x) : i ∈ x.bodyIds := by
  simp only [Extract.area,Data.bodyIds,Data.ids,List.tail_cons,List.mem_append] at *
  tauto

theorem address_off (nd : x.bodyIds.Nodup) (m : v ∈ x.all) : v.addr ∉ Extract.area x := by
  intro mem
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
  have atLoc : v.addr ∈ x.all.map Loc.addr := List.mem_map_of_mem m
  have pair := List.mem_append_left (x.all.map Loc.cache) atLoc
  have lane := List.mem_append_left (x.all.map Loc.node) pair
  rcases List.mem_append.mp mem with k|k
  · rcases List.mem_append.mp k with k|k
    · exact nd.1.1.1.2.2 _ atLoc _ k rfl
    exact nd.1.2.2 _ lane _ k rfl
  exact nd.2.2 _ (List.mem_append_left _ lane) _ k rfl

def rewind (x : Data) (i : ℕ) (r : Row) : Row :=
  fun j => if port x i j then .nil else r j

theorem rewind_off (m : i ∉ Extract.area x) (r : Row) : rewind x i r = r := by
  funext j
  exact ite_eq_right (fun h : port x i j => m h.mem)

def stripped (x : Data) (i : ℕ) (r : Row) : Row :=
  if i ∈ x.all.map Loc.addr then Function.update (rewind x i r) 6 .nil else rewind x i r

def placed (x : Data) (root : ℕ) (tab : IncidentTable) (g : Heap) :=
  mapped g (x.liveIds root tab) (rewind x)

def body (x : Data) (g : Heap) := mapped g x.bodyIds (stripped x)
def base (x : Data) (root : ℕ) (g : Heap) := (body x g).insert root (headerRow x)

end GraphRows
end DCH.Unified.Merger.PhysMergerFinal.Finish
