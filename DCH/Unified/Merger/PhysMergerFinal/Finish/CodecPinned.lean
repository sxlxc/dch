module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecBases
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinMask
import Mathlib.Tactic

/-! The untouched spine already supplies every site and owner port and all restored shortcuts have live guards. -/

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

open PinCourse

def standing (x : Data) : SpineBack.Window :=
  ⟨⟨spine x,[],[]⟩,fun _ => ⟨[],[],[]⟩,fun _ => [],fun _ => [],fun _ => [],
    fun _ => .nil,by simp,by simp⟩

theorem traced_line (linked : SitesLinked x h) : Extract.line h (Extract.addresses x) := by
  have read {l r : List ℕ} {i : ℕ} (eq : Extract.addresses x = l ++ i::r) :
      ∃ row, h.lookup i = some row ∧ row 7 = optPtr l.getLast? ∧ row 8 = DisjointCore.front r := by
    obtain ⟨pre,t,cut,rfl,rem⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨z,post,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp rem
    simpa [DisjointCore.front] using linked pre z post cut
  constructor
  · apply of_links
    intro l i r e
    obtain ⟨row,lk,_,q⟩ := read e
    exact ⟨row,lk,q⟩
  apply of_links
  intro l i r e
  have rev := congrArg List.reverse e
  simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,
    List.singleton_append] at rev
  obtain ⟨row,lk,p,_⟩ := read rev
  exact ⟨row,lk,by simpa only [List.getLast?_reverse,DisjointCore.front] using p⟩

theorem stationary_ports (linked : SitesLinked x h)
    (order : ∀ d, (spine x).filter (fun z => z.polarity == d) = History.plain x d)
    (owner : ∀ o ∈ DisjointCoreFront.owners x, ∀ row, h.lookup o.addr = some row →
      PinCourse.Pointer (row 6) ∧ PinCourse.Pointer (row 7))
    (cut : CutEndpoints x h) (cache : SpineCore.Init.Pin.Caches x h) :
    PinCourse.Ports x h (standing x) := by
  refine ⟨?_,?_,⟨trivial,trivial⟩,owner,cut,cache⟩
  · intro z m e
    obtain ⟨d,mz⟩ := Log.group m
    have hit := plain_iff mz e
    rw [← order] at hit
    exact .inl (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mp hit).1))
  · change Extract.line h (Extract.addresses x ++ [])
    rw [List.append_nil]
    exact traced_line linked

theorem prior_owner_port (live : LiveGraph x root base outer tab₀)
    (ov : SpineOverlay x outer h) (mo : o ∈ DisjointCoreFront.owners x) :
    ∃ row, h.lookup o.addr = some row ∧ PinCourse.Pointer (row 6) ∧ PinCourse.Pointer (row 7) := by
  have off := (zone_off live.graph.unique (List.mem_append_right _ (owner_in mo))).2
  obtain ⟨z,m,e⟩ := List.mem_filterMap.mp mo
  obtain ⟨_,rd,_⟩ := owner_access live.graph m e
  have old : outer.lookup o.addr = some (ownerRow o z.addr) := by
    refine (live.placed.keep _ (Finmap.mem_of_lookup_eq_some rd) ?_).trans rd
    intro v mv
    have n := List.mem_toFinset.mp mv
    exact ⟨fun e => off (e.symm ▸ loc_key n),fun e => off (e.symm ▸ cache_key n)⟩
  obtain ⟨row,rd,fields⟩ := ov.rows _ _ old
  have field (j) (nil : ownerRow o z.addr false j = .nil) : PinCourse.Pointer (row j) := by
    rcases fields j with eq|⟨_,_,⟨i,_,ptr⟩,_⟩
    · exact .inl (eq.trans nil)
    exact .inr ⟨i,ptr⟩
  exact ⟨_,rd,field 6 rfl,field 7 rfl⟩

include w stk pro
theorem Repaired.renew_owner (o : OwnerRec)
    (mo : o ∈ DisjointCoreFront.owners (Codec.candidate x y ll rr stream))
    (row : Row) (rd : (finalHeap win D I J G u' p q).lookup o.addr = some row) :
    PinCourse.Pointer (row 6) ∧ PinCourse.Pointer (row 7) := by
  obtain ⟨_,_,live,ov⟩ := stk.valid
  rw [owners_candidate] at mo
  obtain ⟨o,m_old,rfl⟩ := List.mem_map.mp mo
  rw [reowner_addr] at rd
  obtain ⟨_,lk,p,q⟩ := prior_owner_port live ov m_old
  obtain ⟨_,get,left,right⟩ := w.carries pro.mask (D:=D) (u':=u') o m_old _ lk
  cases Option.some.inj (get.symm.trans rd)
  rw [left,right]
  exact ⟨p,q⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
