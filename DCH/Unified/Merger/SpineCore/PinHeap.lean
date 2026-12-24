module
public import DCH.Unified.Merger.SpineCore.PinInput
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Pin
open Axis
variable {x : Data} {g h f base k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {A I : Inputs} {v : Loc} {z : SiteData} {d : Bool}
  {vs : List Loc} {zs : List SiteData}

def Caches (x : Data) (h : Heap) :=
  ∀ v ∈ x.all, ∃ row, h.lookup v.cache = some row ∧
    (row 8 = .nil ∨ ∃ z ∈ spine x, row 8 = .ptr z.addr)

structure State (x : Data) (g h : Heap) : Prop extends Mask g h (schedule x) where
  links : SitesLinked x h
  caches : Caches x h

def write (h : Heap) (v : Loc) (z : SiteData) := updField h (some v.cache) 8 (.ptr z.addr)

theorem away (graph : Graph x r base) (mv : v ∈ x.all) :
    v.cache ≠ r ∧ v.cache ∉ Ends.cuts x ∧ v.cache ∉ x.both.flatMap SiteData.ids := by
  obtain ⟨root,nd⟩ := List.nodup_cons.mp graph.unique
  have m := List.mem_append_left (x.all.map Loc.node)
    (List.mem_append_right (x.all.map Loc.addr) (List.mem_map_of_mem (f:=Loc.cache) mv))
  obtain ⟨lane,_,dis⟩ := List.nodup_append.mp nd
  have off := (List.nodup_append.mp lane).2.2
  exact ⟨fun e => root (e ▸ List.mem_append_left _ (List.mem_append_left _ m)),
    fun n => off _ m _ ((Cut.addr_sub _).subset n) rfl,
    fun n => dis _ (List.mem_append_left _ m) _ n rfl⟩

theorem site_mem (mz : z ∈ spine x) : z.addr ∈ x.both.flatMap SiteData.ids :=
  List.mem_flatMap.mpr ⟨z,(spine_scan x).sub mz,List.mem_cons_self⟩

theorem initial (live : LiveGraph x r base g tab) (m : Linked x r g h) : State x g h := by
  refine ⟨m.toMask,m.links,?_⟩
  intro v mv
  obtain ⟨_,off,far⟩ := away live.graph mv
  have ne : v.cache ∉ (spine x).map SiteData.addr := by
    intro n
    obtain ⟨z,mz,e⟩ := List.mem_map.mp n
    exact far (e ▸ site_mem mz)
  rw [m.elsewhere _ ne off]
  exact ⟨_,live.placed.cache v (List.mem_toFinset.mpr mv),.inl rfl⟩

theorem permit (live : LiveGraph x r base g tab) (mv : v ∈ x.lane d) :
    Allowed g (schedule x) v.cache 8 := by
  have patch : (⟨v.cache,8,8⟩ : Patch) ∈ (jobs x d .lane).map Phase.lane.patch :=
    List.mem_map.mpr ⟨laneEntry v,List.mem_map_of_mem mv,rfl⟩
  refine ⟨by decide,⟨_,live.placed.cache v (List.mem_toFinset.mpr (inAll mv)),rfl⟩,
    ⟨v.cache,8,8⟩,?_,rfl,.inl rfl⟩
  cases d <;> simp only [schedule,List.mem_append] <;> tauto

theorem update (live : LiveGraph x r base g tab) (st : State x g h) (sp : Split k h f)
    (mv : v ∈ x.lane d) (mz : z ∈ spine x) :
    State x g (write h v z) ∧ Split (write k v z) (write h v z) f ∧
    Extract.Pin (write h v z) v (.ptr z.addr) := by
  obtain ⟨_,lk,_⟩ := st.caches v (inAll mv)
  have hit := updField_lookup_self 8 (.ptr z.addr) lk
  obtain ⟨_,rd,_⟩ := site live st.toMask mz
  have vz : Valid g (some z.addr) := by
    rintro _ eq
    obtain rfl := Option.some.inj eq
    rw [←st.keys];exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
  refine ⟨⟨install st.toMask (fun i e => Option.some.inj e ▸ permit live mv) vz,?_,?_⟩,
    separate sp st.toMask (Ends.cache live (inAll mv)) 8 _,_,hit,Function.update_self ..⟩
  · intro l u p cut
    have far := (away live.graph (inAll mv)).2.2
    have n := site_mem (show u ∈ spine x by simp [cut])
    rw [write,updField_lookup_ne _ _ (show some v.cache ≠ some u.addr from
      fun e => far ((Option.some.inj e).symm ▸ n))]
    exact st.links _ _ _ cut
  intro w mw
  by_cases e : v.cache = w.cache
  · rw [←e];exact ⟨_,hit,.inr ⟨_,mz,Function.update_self ..⟩⟩
  rw [write,updField_lookup_ne _ _ (by simpa using e : some v.cache ≠ some w.cache)]
  exact st.caches w mw

end Pin

end DCH.Unified.Merger.SpineCore.Init
