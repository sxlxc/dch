module
public import DCH.Unified.Merger.TwoPhaseEngine.ChildFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay Fusion
open scoped Classical

variable {x : Data} {sd back : Bool} {f h g : Heap} {s : State} {z : SiteData} {d : BoundRec}
  {j : ColumnRay.Shot} {a b : Loc}

structure ReadBound (x : Data) (sd : Bool) (f h : Heap) (d : BoundRec) : Prop where
  lines : ∀ l ∈ d.line, h.lookup l.addr = some (lineRow l)
  visible : Access.Supported f d
  ends : ∀ l ∈ facingLine d, Ends f l
  orient : d.kind = .established → ∀ l ∈ d.line, ∀ a ∈ l.hitA, ∀ b ∈ l.hitB,
    ColumnRay.Oriented x (!sd) a b

theorem Resident.readBound (res : Resident x sd f s z)
    (same : ∀ k ∈ descriptors z, h.lookup k = s.heap.lookup k) (m : d ∈ [z.lo,z.hi]) :
    ReadBound x sd f h d := by
  refine ⟨?_,?_,?_,res.orient _ List.mem_cons_self _ m⟩
  · intro l ml
    rw [same]
    · exact res.lines _ (by simp at m;rcases m with rfl|rfl <;> tauto)
    change d.line = some l at ml
    simp at m
    rcases m with rfl|rfl <;> simp [descriptors,ml]
  · simp at m
    rcases m with rfl|rfl
    · exact res.visible.1
    exact res.visible.2
  intro l ml
  exact res.ends _ (by simp at m;rcases m with rfl|rfl <;> tauto)

theorem known_pair (pin : PinnedLane x f sd) (hit : ColumnRay.Oriented x sd a b) :
    Access.Known f a ∧ Access.Known f b := by
  rcases hit with ⟨_,_,_,eq⟩|⟨k,m,rfl,rfl⟩
  · exact ⟨pin.caches _ (by simp [eq]),pin.caches _ (by simp [eq])⟩
  obtain ⟨⟨l,r⟩,_⟩ := pin.pins _ _ m
  exact ⟨⟨_,l,rfl,rfl,rfl⟩,⟨_,r,rfl,rfl,rfl⟩⟩

def Wall (f : Heap) (d : BoundRec) :=
  ∀ l ∈ d.line, l.hitB = none → ∀ a ∈ l.hitA, Access.Known f a

theorem Written.readBound (written : Written g j back z) (pin : PinnedLane x f (!sd))
    (ends : Ends f j.line) (same : h.lookup j.line.addr = g.lookup j.line.addr)
    (ins : Inscribed x (!sd) g (boundary z back)) (wall : Wall f (boundary z back)) :
    ReadBound x sd f h (boundary z back) := by
  obtain ⟨⟨a,b,rt,rfl⟩,_⟩ := written
  have eq : boundary (Scan.finished j.site back j.line a b rt) back =
      Scan.installHit (j.bound back) j.line a b rt := by cases back <;> rfl
  rw [eq] at ins wall ⊢
  let l := Scan.record j.line a b rt
  obtain ⟨rd,hit⟩ := ins l rfl
  refine ⟨?_,?_,?_,fun _ l m => (ins l m).2⟩
  · intro v mv
    obtain rfl := Option.mem_some_iff.mp (show v ∈ some l from mv)
    exact same.trans rd
  · intro _ v mv
    obtain rfl := Option.mem_some_iff.mp (show v ∈ some l from mv)
    refine ⟨cache_tag ends.1,cache_tag ends.2,?_,?_⟩
    · intro u m
      cases e : l.hitB with
      | none => exact wall l rfl e _ m
      | some y => exact (known_pair pin (hit _ m y e)).1
    exact fun _ m => (known_pair pin (hit a rfl _ m)).2
  intro v mv
  obtain rfl := Option.mem_some_iff.mp (show v ∈ some l from mv)
  exact ends

end DCH.Unified.Merger.TwoPhaseEngine.Refine
