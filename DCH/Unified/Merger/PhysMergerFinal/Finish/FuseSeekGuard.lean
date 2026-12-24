module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseSeekNext
import Mathlib.Tactic

/-! A routed probe uses the current guard cache and compares its tag with the stored tip. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



open SpineCore.Init Overlay Start.Fixed
variable {J A : Inputs} {G : Finset Point} {name : TieBookWrapper.Name}
  {e : BoundRec} {job : Job} {east high : Bool} {pt : Point}
  {m : ℝ} {ll rr : Option Loc} {ray : Line}

def Chosen (x : Data) (A : Inputs) (τ : Params) (d east : Bool)
    (g : Heap) (e : BoundRec) (m : ℝ) :=
  ∃ ll, Found g east e.addr (token ll) ∧
    Answer east τ (A.side d).toFinset (x.family τ d) m (x.lane d) ll

theorem cut_read (witness : EndRows x (!d) g e) (kind : e.kind = .established)
    (cur : ray ∈ e.line) (route : ray.route = some c.addr) (east : Bool)
    (gate : Slot g c.addr (rail east) (.ptr v.cache)) :
    Load g east e.addr v (.ptr c.addr) := by
  obtain ⟨_,rd,field⟩ := witness.bound
  obtain ⟨_,lk,data⟩ := witness.line _ cur
  change e.line = some ray at cur
  exact .cut ⟨_,rd,(field 0 (by decide)).trans (by rw [show boundRow e .nil 0 = .scalar e.kind.code from rfl,kind]; rfl)⟩
    ⟨_,rd,(field 2 (by decide)).trans (by change optPtr (e.line.map Line.addr) = .ptr ray.addr; rw [cur];rfl)⟩
    ⟨_,lk,(data 4 (by decide)).trans (by change optPtr ray.route = .ptr c.addr; rw [route];rfl)⟩ gate

theorem guard_choice (st : Chord.State x root h) (mask : Compressed x h g)
    (a : ProbeFacts x A τ d) (mc : c ∈ x.cuts d)
    (eq : w = ⟨c.left.eval τ,c.right.eval τ,(a.cert.directions d).valid c mc⟩)
    (at_ : m ∈ w.extent (upperClosure (A.side d).toFinset))
    (witness : EndRows x (!d) g e) (kind : e.kind = .established)
    (cur : ray ∈ e.line) (route : ray.route = some c.addr) (east : Bool) :
    Chosen x A τ d east g e m := by
  obtain ⟨l,r,br,⟨one,two⟩,_,lk,u,v,p,q⟩ := st.guards d c mc
  let target := facingGuard east l r
  let point := tip east c
  have live : target ∈ x.lane d := by cases east; exact br.left; exact br.right
  have gate : Slot g c.addr (rail east) (.ptr target.cache) := by
    apply packed_slot mask (by cases east <;> decide)
    exact ⟨_,lk,by cases east; exact p; exact q⟩
  have defn : Slot g c.addr (pointField east) (.ptr point.cache) := by
    apply packed_slot mask (by cases east <;> decide)
    exact ⟨_,lk,by cases east; exact u; exact v⟩
  have tag : TaggedPointRow g point.cache point.point := by
    apply packed_point mask
    exact ⟨cutPointRow point.point,by cases east; exact one; exact two,rfl,rfl,rfl⟩
  have loaded := cut_read witness kind cur route east gate
  have back := packed_slot mask (show (6 : Fin 10) ≠ 7 by decide) (cache st live).1
  have val := (cached st mask live).tag
  by_cases same : target.point = point.point
  · obtain ⟨ll,slot,sub,first_⟩ := Seek.next st mask a live east
    exact ⟨ll,⟨target,back,.inr ⟨_,loaded,⟨_,_,defn,tag,val,fun _ => slot,
      fun ne => (ne same).elim⟩⟩⟩,sub,fun z mz =>
      (beyond a mc br mz eq at_ east).trans <| Iff.trans
        ⟨fun h => h.2 same,fun h => ⟨h.le,fun _ => h⟩⟩ (first_ z mz)⟩
  refine ⟨some target,⟨target,back,.inr ⟨_,loaded,⟨_,_,defn,tag,val,
    fun eq => (same eq).elim,fun _ => rfl⟩⟩⟩,?_,?_⟩
  · intro z mz
    exact Option.some.inj (show some target = some z from mz) ▸ live
  intro z mz
  refine (beyond a mc br mz eq at_ east).trans ?_
  simp only [Option.mem_def,Option.some.injEq,exists_eq_left']
  exact and_iff_left (fun eq => (same eq).elim)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.Seek
