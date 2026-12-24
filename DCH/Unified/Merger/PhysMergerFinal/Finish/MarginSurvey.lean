module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexMargin
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Indexing
open DisjointCoreCreate InitLane
open DisjointCoreBack (Segment)
variable {M : Layout} {h g : Heap} {x : Data} {d : Bool} {l t : Segment} {P : ℕ → Prop}

theorem PinsAt.transport (pin : PinsAt M x h) (eq : Steady M h g) : PinsAt M x g := by
  refine ⟨⟨pin.links.unique,?_,fun v m => eq.read (pin.cache _ m) (pin.links.back _ m)⟩,
    fun v m => (pin.origin v m).keep eq,pin.cache,
    fun c m => ⟨eq.mem (pin.cut _ m).1,(pin.cut _ m).2⟩⟩
  intro d
  have path := pin.links.path d
  have sub : x.lane d ⊆ x.all := by cases d <;> simp [Data.all]
  generalize x.lane d = vs at *
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨⟨r,lk,link⟩,rest⟩ := path
    exact ⟨⟨_,(eq.2 _ (pin.origin _ (sub List.mem_cons_self)).stable).trans lk,link⟩,
      ih rest (fun _ m => sub (.tail _ m))⟩

theorem Margin.transport (margin : Margin M P x h l) (eq : Steady M h g) :
    Margin M P x g l :=
  ⟨fun i m => ⟨eq.mem (margin.side i m).1,(margin.side i m).2⟩,margin.rows,margin.caches⟩

theorem Records.transport (records : Records x h d l.fresh)
    (margin : Margin M P x h l) (eq : Steady M h g) : Records x g d l.fresh := by
  intro pre z tail cut
  have keep {i} (m : i ∈ z.ids) : g.lookup i = h.lookup i :=
    eq.2 _ (margin.rows _ (List.mem_flatMap.mpr ⟨z,by simp [cut],m⟩)).1
  have move {b : BoundRec} (w : b = z.lo ∨ b = z.hi)
      (old : b.stored x h) : b.stored x g := by
    refine ⟨old.1,(keep ?_).trans old.2.1,?_⟩
    · rcases w with rfl | rfl <;> simp [SiteData.ids]
    intro line m
    obtain ⟨a,b',lk,c⟩ := old.2.2 line m
    refine ⟨a,b',(keep ?_).trans lk,c⟩
    rcases w with e|e <;> subst b <;> simp [SiteData.ids,show _ = some line from m]
  obtain ⟨⟨p,q,r,s,lk⟩,lo,hi,wall,owner,span⟩ := records pre z tail cut
  exact ⟨⟨_,_,_,_,(keep List.mem_cons_self).trans lk⟩,
    move (.inl rfl) lo,move (.inr rfl) hi,wall,owner,span⟩

theorem Survey.transport (survey : Survey M P x h l t) (eq : Steady M h g) :
    Survey M P x g l t :=
  ⟨survey.pins.transport eq,survey.west.transport survey.low eq,
    survey.east.transport survey.high eq,survey.low.transport eq,survey.high.transport eq,
    survey.disjoint,survey.side,survey.clear⟩

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
