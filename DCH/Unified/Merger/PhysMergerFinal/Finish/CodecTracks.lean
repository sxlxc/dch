module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecDeliver
import Mathlib.Tactic

/-! Show that incidence writes leave every search row intact, even when two writes share a locator. -/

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
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

open Set Overlay
variable {S T : Finset Point} {o : OwnerRec} {z₀ : SiteData}

open DisjointCoreCreate.Bridge (Consecutive from_adjacent)
variable {A B : Inputs} {q : Point}

open Start.Bridge
open SymbolicBridgeSearch (SymSep SymSepRow)
open DisjointCoreBack LocalSearch GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {pool : Finset Point} {item : Event} {m n : Mem}

open GuardWindow MergerBands DCH.Merger.Physical
open GuardWindow.Queue (Sound Ticket contact)
variable {answer : SearchResult} {qry : Update.Query}

variable {t : Device} {src dst : Loc}

variable {done_ : Heap}

open Crossing
variable {k₁ k₂ : ℕ} {s t : Whole}

variable {win : Hull.Window} {ll rr : Option Refit}

open TieBookWrapper (values delivered)
variable {u' : Name} {edgeList : List Hull.Edge}

open TwoPhaseEngine
variable {q : Heap}

variable {z : Refit} {reg : Fin WSlate → Word} {opt : Option Refit}
  (w : Surveyed root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂)

include w
theorem Surveyed.apart {u : Loc} {d' : Bool} (mv : v ∈ y.lane d) (mu : u ∈ y.lane d')
    (eq : v.node = u.node) : d = d' := by
  obtain ⟨_,rd,e⟩ := node_live (w.ready.guard.1 d) mv
  obtain ⟨_,lk,g⟩ := node_live (w.ready.guard.1 d') mu
  rw [eq] at rd
  cases Option.some.inj (rd.symm.trans lk)
  have same := Word.ptr.inj (e.symm.trans g)
  obtain ⟨_,rd,p⟩ := w.ready.guard.2.1 _ v mv
  obtain ⟨_,lk,q⟩ := w.ready.guard.2.1 _ u mu
  rw [same] at rd
  cases Option.some.inj (rd.symm.trans lk)
  have bit := p.symm.trans q
  cases d <;> cases d' <;> first | rfl | simp [TieBookWrapper.bit] at bit

theorem Surveyed.tracks : DisjointCoreBack.Tracks y y.jump done_ := by
  refine ⟨w.ready.guard.1,?_⟩
  intro d d' ne i mi mn
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mi
  obtain ⟨u,mu,eq⟩ := List.mem_map.mp mn
  exact ne (w.apart mv mu eq.symm)

theorem Surveyed.no_node (m : i ∈ DisjointCoreFront.nodes y d) (rd : done_.lookup i = some row)
    (test : ∀ z, row 2 ≠ .scalar z) : False := by
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,_,eq⟩ := List.append_of_mem mv
  obtain ⟨_,_,_,_,lk⟩ := TaggedLane.read (w.ready.guard.1 d) eq
  obtain rfl := Option.some.inj (rd.symm.trans lk)
  exact test _ rfl

theorem Surveyed.via_index (mv : v ∈ y.all) (path : Via done_ v i) :
    DisjointCoreBack.Away y i := by
  obtain ⟨d,m⟩ : ∃ d, v ∈ y.lane d :=
    (List.mem_append.mp mv).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
  obtain ⟨old,_,_,_,phase,lane,_⟩ := w.phase
  obtain ⟨_,_,⟨_,_,_,_,_,link⟩,_,mask,bl,_⟩ := phase.prior
  have oldMem : v ∈ old.lane d := by rw [←lane];exact m
  obtain ⟨_,j,⟨_,rd,ptr,_⟩,record⟩ := link.join.live (link.source oldMem)
  obtain ⟨_,lk,addr⟩ := path.loc
  rw [(link.unwritten oldMem bl).1,mask.read rd] at lk
  cases Option.some.inj lk
  have pos : i = j.addr := Word.ptr.inj (addr.symm.trans ((compress_other (by decide)).trans ptr))
  subst i
  obtain ⟨r,get,fields⟩ := bl.read _ _ (mask.read record)
  intro _ hit
  apply w.no_node hit get
  intro z
  rw [fields,compress_other (by decide)]
  split
  · simp
  change optPtr j.sourceLeft ≠ .scalar z
  cases j.sourceLeft <;> simp [optPtr]

theorem Surveyed.applied (plan : Planned x y J G a.pivot d reg k done_ opt)
    (base : Heap) {side : Bool} (hit : i ∈ DisjointCoreFront.nodes y side) :
    (Applied base opt).lookup i = base.lookup i := by
  cases opt with
  | none => rfl
  | some z =>
    obtain ⟨_,⟨⟨_,rd,p,_⟩,L,R,A,B⟩,_,_,_,_,_,_,_,geom,_⟩ := plan
    obtain ⟨spec,hl,hr⟩ := geom.spec
    have sub : [z.l,z.r,z.old.leftSrc,z.old.rightSrc] ⊆ y.all := by
      rw [←hl,←hr];exact spec.members
    have o : z.old.addr ≠ i := by
      rintro rfl
      exact w.no_node hit rd (fun _ => by rw [p];simp)
    have dis {v j} (via : Via done_ v j) (mv : v ∈ [z.l,z.r,z.old.leftSrc,z.old.rightSrc]) :
        some j ≠ some i := fun eq => w.via_index (sub mv) via _ (Option.some.inj eq ▸ hit)
    simp only [Applied,Refit.retie,updField_lookup_ne _ _ (mt Option.some.inj o),
      updField_lookup_ne _ _ (dis L (by simp)),updField_lookup_ne _ _ (dis R (by simp)),
      updField_lookup_ne _ _ (dis A (by simp)),updField_lookup_ne _ _ (dis B (by simp))]

omit w in
theorem Repaired.tracks
    (out : Repaired root I J K G u b p pkt h g f s t x y a lo hi vs done_ k₁ k₂ ll rr win)
    (mask : Compressed y q (dressed ll rr done_)) : DisjointCoreBack.Tracks y y.jump q := by
  obtain ⟨_,prior,left,right⟩ := out.prior
  apply prior.tracks.move
  intro _ i m
  rw [←mask.keep (prior.nodes m),dressed,prior.applied right _ m,prior.applied left _ m]

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
