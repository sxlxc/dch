module

public import DCH.Merger.VertexCutArray
public import DCH.Merger.RenewedSpacing
import Mathlib.Tactic

/-! A joint forward scan of the new input vertices and the stored old
shortcut extents. A line outside the current guard cannot cut this
vertex because its new extent is contained in its old extent. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set
open scoped Classical

structure CutGuard where
  cut : Shortcut
  lo : ℝ
  hi : ℝ
  width : lo ≤ hi

def CutGuard.fromVertices (s : Shortcut) : CutGuard := ⟨s,s.left.1,s.right.1,s.ordered.le⟩

structure MarkedVertex where
  p : Point
  owner : Option Shortcut

def MarkedVertex.project (v : MarkedVertex) : Point :=
  match v.owner with | none => v.p | some k => (v.p.1,k.height v.p.1)

@[simp] theorem MarkedVertex.project_x (v : MarkedVertex) : v.project.1=v.p.1 := by cases v with | mk p o => cases o <;> rfl

def MarkedVertex.Valid (v : MarkedVertex) (H : Finset Shortcut) : Prop :=
  (∀ k, v.owner=some k ↔ k∈H ∧ k.height v.p.1 < v.p.2)

def cutOwners : List CutGuard → List Point → List MarkedVertex × ℕ
  | _,[] => ([],0)
  | [],p::P =>
    let tail := cutOwners [] P
    (⟨p,none⟩ :: tail.1,tail.2+1)
  | k::K,p::P =>
    if p.1 < k.lo then
      let tail := cutOwners (k::K) P
      (⟨p,none⟩::tail.1,tail.2+1)
    else if k.hi < p.1 then
      let tail := cutOwners K (p::P)
      (tail.1,tail.2+2)
    else
      let o := if k.cut.height p.1 < p.2 then some k.cut else none
      let tail := cutOwners (k::K) P
      (⟨p,o⟩::tail.1,tail.2+3)
termination_by G V => G.length+V.length

theorem cutOwners_cost (G : List CutGuard) (V : List Point) :
    (cutOwners G V).2 ≤ 3*V.length+2*G.length := by
  match G,V with
  | _,[] => simp [cutOwners]
  | [],p::P => have h := cutOwners_cost [] P; simp only [cutOwners,List.length_cons,List.length_nil] at h ⊢; omega
  | g::G,p::V =>
    rw [cutOwners]
    split
    · have := cutOwners_cost (g::G) V; simp at *; omega
    · split
      · have := cutOwners_cost G (p::V); simp at *; omega
      · have := cutOwners_cost (g::G) V; simp at *; omega
termination_by G.length+V.length

def Guarded (G : List CutGuard) (H : Finset Shortcut) (V : List Point) : Prop :=
  (∀ g ∈ G, g.cut∈H) ∧ ∀ p ∈ V, ∀ k ∈ H, k.height p.1 < p.2 → ∃ g ∈ G, g.cut=k ∧ p.1 ∈ Icc g.lo g.hi

theorem cutOwners_correct (G : List CutGuard) (V : List Point) (H : Finset Shortcut)
    (guards : Guarded G H V) (sortV : V.Pairwise fun a b => a.1 < b.1)
    (sortG : G.Pairwise fun a b => a.hi < b.lo) :
    (cutOwners G V).1.map MarkedVertex.p=V ∧ ∀ v ∈ (cutOwners G V).1, v.Valid H := by
  match G,V with
  | _,[] => simp [cutOwners]
  | [],p::P =>
    have recurResult := cutOwners_correct [] P H ⟨guards.1,fun z hz => guards.2 z (List.mem_cons_of_mem _ hz)⟩ (List.pairwise_cons.mp sortV).2 sortG
    simp only [cutOwners,List.map_cons,recurResult.1,List.mem_cons,true_and,forall_eq_or_imp]
    refine ⟨fun k => ⟨by simp,fun h => ?_⟩,recurResult.2⟩
    obtain ⟨g,mem,_⟩ := guards.2 p (by simp) k h.1 h.2
    contradiction
  | g::G,p::P =>
    have sep := (List.pairwise_cons.mp sortG).1
    have recurResult := fun (_ : Unit) => cutOwners_correct (g::G) P H
      ⟨guards.1,fun z hz => guards.2 z (List.mem_cons_of_mem _ hz)⟩ (List.pairwise_cons.mp sortV).2 sortG
    have active (k) (hk : k∈H) (lt : k.height p.1<p.2) := guards.2 p (by simp) k hk lt
    rw [cutOwners]
    split
    next left =>
      obtain ⟨map,valid⟩ := recurResult ()
      refine ⟨by simp [map],?_⟩
      rintro v mem
      rcases List.mem_cons.mp mem with rfl|hm
      · intro k
        refine ⟨by simp,fun h => ?_⟩
        obtain ⟨d,hd,_,rng⟩ := active k h.1 h.2
        rcases List.mem_cons.mp hd with rfl|hd
        · exact (left.not_ge rng.1).elim
        · exact ((left.trans_le g.width).trans (sep d hd)).not_ge rng.1 |>.elim
      · exact valid _ hm
    next nl =>
      split
      next right =>
        have tail : Guarded G H (p::P) := by
          refine ⟨fun z hz => guards.1 z (List.mem_cons_of_mem _ hz),?_⟩
          intro z hz k hk lt
          obtain ⟨d,hd,eq,rng⟩ := guards.2 z hz k hk lt
          refine ⟨d,(List.mem_cons.mp hd).resolve_left ?_,eq,rng⟩
          rintro rfl
          have le := (List.pairwise_cons.mp sortV).1
          rcases List.mem_cons.mp hz with rfl|hz
          · exact right.not_ge rng.2
          · exact (right.trans (le z hz)).not_ge rng.2
        have r := cutOwners_correct G (p::P) H tail sortV (List.pairwise_cons.mp sortG).2
        exact r
      next remaining =>
        obtain ⟨map,valid⟩ := recurResult ()
        refine ⟨by simp [map],?_⟩
        intro v mem
        rcases List.mem_cons.mp mem with rfl|hm
        · intro k
          change (if g.cut.height p.1<p.2 then some g.cut else none)=some k ↔ _
          constructor
          · split
            next lt => rintro ⟨⟩; exact ⟨guards.1 _ (by simp),lt⟩
            next => simp
          · rintro ⟨inH,less⟩
            obtain ⟨d,hd,eq,rng⟩ := active k inH less
            rcases List.mem_cons.mp hd with rfl|hd
            · simp [eq,less]
            · exact (remaining ((sep d hd).trans_le rng.1)).elim
        · exact valid _ hm
termination_by G.length+V.length
decreasing_by all_goals simp_wf

theorem guards_of_extents {S T : Finset Point} (G : List CutGuard) (H : Finset Shortcut)
    (members : ∀ k, k ∈ H ↔ ∃ g ∈ G, g.cut=k) (bounds : ∀ g ∈ G, g.cut.extent (upperClosure T) ⊆ Icc g.lo g.hi)
    (shrinks : upperClosure S ⊆ upperClosure T) : Guarded G H (UpperChain S) := by
  refine ⟨fun g hg => (members g.cut).mpr ⟨g,hg,rfl⟩,?_⟩
  intro p hp k hk above
  obtain ⟨g,hg,rfl⟩ := (members k).mp hk
  obtain ⟨y,le,hy⟩ := shrinks (mem_upperChain.mp hp).1
  exact ⟨g,hg,rfl,bounds g hg (show p.1 ∈ g.cut.extent (upperClosure T) from ⟨y,above.le.trans le,hy⟩)⟩

end DCH.Merger.Overlay
