module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecPinned
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecLogical
import Mathlib.Tactic

/-! The actual post-edit heap again has the funded graph, historical certificates and all archive guard invariants. -/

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
include stk

include w pro

theorem Repaired.overlay (logic : Logical (Codec.candidate x y ll rr stream) J G u')
    (raw : GraphRows.Raw (Codec.candidate x y ll rr stream) root seat
      (finalHeap win D I J G u' p q)) :
    let z := Codec.candidate x y ll rr stream
    let hh := finalHeap win D I J G u' p q
    SpineOverlay z (GraphRows.placed z root seat hh) hh := by
  let z := Codec.candidate x y ll rr stream
  let hh := finalHeap win D I J G u' p q
  obtain ⟨_,_,_,old⟩ := stk.valid
  have geom := w.geometry pro raw.unique logic.cert
    (w.owner_links (w.carries (D:=D) (u':=u') pro.mask))
  have order : ∀ d, (spine z).filter (fun z => z.polarity == d) = History.plain z d := by
    intro d
    unfold z
    rw [candidate_plain,candidate_spine,old.streams]
  have links := w.sites pro stk old
  have cut := w.endpoints pro stk logic old
  have cache : SpineCore.Init.Pin.Caches z hh := by
    obtain ⟨τ,cert,at_⟩ := (logic.cert.and geom).exists
    obtain ⟨_,e⟩ := at_ _ cert
    intro v mv
    obtain ⟨row,lk,_⟩ := raw.cache v mv
    refine ⟨_,lk,?_⟩
    rcases e.assigned v mv row lk with no|⟨_,z,m,pin,_⟩
    · exact .inl no
    exact .inr ⟨_,m,pin⟩
  have port := stationary_ports links order (w.renew_owner pro stk) cut cache
  have mask := raw.unmask (fun _ _ lk _ m => port.local raw lk m)
  refine ⟨mask,?_,order,links,cut,cache,geom⟩
  rw [candidate_spine];exact old.nonempty

omit stk in
theorem Repaired.funded (funds : FundedAt (Traversal.indexed α β) D root I K u k h x)
    (dir : DirStored10 D f (I.points ∪ pkt.toFinset))
    (input : Supplied D f (s.reg (Codec.front 1)) false pkt) (empty : EmptyIndex y)
    (rows : Canonical y q) :
    let z := Codec.candidate x y ll rr stream
    FundedAt (Traversal.indexed α β) D root J G u'
      ((Traversal.indexed α β).pricing.balance J G z)
      (finalHeap win D I J G u' p q) z := by
  obtain ⟨_,_,stk⟩ := w.stock
  obtain ⟨logic,history,extra⟩ := w.logical_candidate pro empty funds.extra
  obtain ⟨_,tbl⟩ := w.table stk logic
  have raw := w.raw pro stk tbl
  have live := w.live pro stk logic extra.2.2.2.1 extra.2.1 rows tbl
  exact ⟨⟨_,_,_,live,logic,w.bases pro funds.graph dir input logic raw live.graph,rfl,
    w.overlay pro stk logic raw,raw.header⟩,history,extra,rfl⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
