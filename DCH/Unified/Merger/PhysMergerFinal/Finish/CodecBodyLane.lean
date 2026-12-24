module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecRimUpdate
import Mathlib.Tactic

/-! Recover exact graph cells after undoing the overlay and incident index in the mathematical projection. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
open Start.Bridge
open DCH.Merger.Physical
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open DCH.JoinDelete.Physical (Directory)
open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
open Set Overlay
variable {b : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params} {p : Point} {k : ℕ}
  {A B : Inputs} {S T : Finset Point} {o : OwnerRec} {z : SiteData}
  {src dst : Loc} {item : Event} {done_ q : Heap} {D : Directory} {u' : Name}
  {k₁ k₂ : ℕ} {s t : Whole} {win : Hull.Window} {ll rr : Option Refit}
  {stream : List Loc} {α β : ℕ} {idx : IncidentRec} {tab : IncidentTable}
  (w : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)


open ArchivePath TaggedLane Crossing
variable {tab₀ : IncidentTable} {base outer : Heap} {col : Fin 4} {j : Fin 10}
  {os : List OwnerRec} {ws : Port → Word}

variable {reg : Fin WSlate → Word} {z₀ : Refit} {opt : Option Refit} {current : Heap}
  {seat : IncidentTable} {new_ : OwnerRec}
open TieBookWrapper (values delivered)
variable (pro : Candidate D root I J K G u u' p x y done_ q ll rr win stream)
variable (stk : Stock x y root h done_ a lo hi vs tab tab₀)

theorem body_in (m : i ∈ laneIds x) : i ∈ x.bodyIds :=
  List.mem_append_left _ (List.mem_append_left _ m)

theorem body_cache {r : Row} (nd : x.bodyIds.Nodup) (m : v ∈ x.all)
    (lk : h.lookup v.cache = some r) (eq : GraphRows.rewind x v.cache r = cached v)
    (free : v.incident = none) : (GraphRows.body x h).lookup v.cache = some (cacheRow v) := by
  have off : v.cache ∉ x.all.map Loc.addr := by
    simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append] at nd
    exact fun n => nd.1.1.1.2.2 _ n _ (List.mem_map_of_mem m) rfl
  rw [GraphRows.body,GraphRows.mapped_read _ (body_in (cache_key m)) lk,
    GraphRows.stripped,ite_eq_right off,eq,cached,free]
  congr 1
  funext j
  fin_cases j <;> rfl

theorem obs_low {r t : Row}
    (get : q.lookup i = some r) (rd : (finalHeap win D I J G u' p q).lookup i = some t)
    (j : Fin 10) (low : j.val < 8) : t j = r j := by
  have field : Hull.Field q i j (r j) := ⟨_,get,rfl⟩
  have now : Hull.Field (finalHeap win D I J G u' p q) i j (r j) :=
    Hull.Field.keep (field.sew fun _ _ => ⟨.inr (by omega),.inr (by omega)⟩) (.inr (by omega))
  obtain ⟨_,lk,eq⟩ := now
  cases Option.some.inj (rd.symm.trans lk)
  exact eq

include w pro stk
theorem Repaired.body_cells (logic : Logical (Codec.candidate x y ll rr stream) J G u')
    (free : y.Unanchored) (current : Canonical y q) (d : Bool) (i : ℕ) (hi : i < (y.lane d).length) :
    let data := Codec.candidate x y ll rr stream
    let h := GraphRows.body data (finalHeap win D I J G u' p q)
    let v := (y.lane d)[i]
    let ids := (y.lane d).map Loc.addr
    v.side = d ∧ (v.base = none ↔ v.virtual = true) ∧ h.lookup v.cache = some (cacheRow v) ∧
      ∃ p q, data.hullLinks v p q ∧
        h.lookup v.addr = some (locRow v (prev ids i) (DisjointCore.next ids i) p q) := by
  let v := (y.lane d)[i]
  have m : v ∈ y.lane d := List.getElem_mem hi
  have nd : (Codec.candidate x y ll rr stream).bodyIds.Nodup :=
    (List.nodup_cons.mp stk.unique).2
  have mem : v ∈ (Codec.candidate x y ll rr stream).all := inAll (x:=y) m
  have clear := free v (inAll m)
  obtain ⟨sd,virt,⟨r,rd,base,nxt,cache,bef,side,node,mark⟩,_⟩ := (current d).cells i hi
  obtain ⟨_,get,eq⟩ := w.cache pro stk (inAll m)
  obtain ⟨l,rt,links,⟨t,left,lh⟩,_,right,rh⟩ := w.after_rim pro stk logic m
  cases Option.some.inj (right.symm.trans left)
  refine ⟨sd,virt,body_cache nd mem get eq clear,l,rt,links,?_⟩

  rw [GraphRows.body,GraphRows.mapped_read _ (body_in (loc_key mem)) left,GraphRows.stripped,
    ite_eq_left (List.mem_map_of_mem mem),GraphRows.rewind_off (GraphRows.address_off nd mem)]
  congr 1
  have field := obs_low rd left
  funext j
  fin_cases j
  · exact (field 0 (by decide)).trans base
  · exact (field 1 (by decide)).trans nxt
  · exact (field 2 (by decide)).trans cache
  · exact (field 3 (by decide)).trans bef
  · exact (field 4 (by decide)).trans (side.trans (congrArg TieBookWrapper.bit sd.symm))
  · exact (field 5 (by decide)).trans node
  · change Word.nil = optPtr v.incident
    rw [clear];rfl
  · exact (field 7 (by decide)).trans mark
  · exact lh
  exact rh

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
