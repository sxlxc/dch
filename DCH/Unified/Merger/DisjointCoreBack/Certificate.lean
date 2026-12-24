module
public import DCH.Unified.Merger.DisjointCoreBack.Reciprocal
public import DCH.Unified.Merger.DisjointCoreBack.Archive
public import DCH.Unified.Merger.DisjointCoreBack.HitOrientation
public import DCH.Unified.Merger.DisjointCoreBack.Spacing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

open DisjointCoreCreate PerturbCmp Filter CertRefine.PerturbBridge
open Archive Incident
open TieBookWrapper (volume)

structure Catalog (p : Plan) (x : Data) (I : Inputs) (G : Finset Point) (u : Point → ℕ) : Prop where
  src : ∀ b, (x.lane b).map Loc.point = source I G b
  names : ∀ q ∈ I.visible, ∃ a ∈ x.lane (Tie.leader I G q),
    a.point = real G (Tie.leader I G q) q ∧ a.addr = u q
  capacity : slots x.both ≤ 256*volume I
  jump : x.jump = installed p.jumps p.jobs
  surviving : Owned x p.jumps
  retained : Retained p x
  polarity : ∀ b, ∀ s ∈ x.archive b, s.polarity = b
  simplePairs : (ownerPairs x).Nodup
  countPairs : (ownerPairs x).length = (mixed x.hull).length
  geometry : ∀ᶠ t in levels, let J := painted t I G
    (∃ a b, Rim.Nested J.left.toFinset J.right.toFinset a b) ∧
    (∀ w ∈ x.all, w.point ∈ activePool I.points) ∧
    (∀ b, (x.lane b).map (Loc.eval t) = J.side b) ∧
    ∀ b, Certified t (J.side b) (J.side (!b)) (x.family t (!b))
      ((x.serial b).filter fun z => z.owner.isNone)

variable {p : Plan} {x : Data} {I : Inputs} {G : Finset Point} {u : Point → ℕ}
  {h : Heap} {z : Hull.Window} {v : TieBookWrapper.Data} {ps : List Point}

theorem Catalog.pairs (a : Catalog p x I G u) (files : Log.Files x h) :
    (ownerPairs x).Perm (mixed x.hull) := by
  have sub : ownerPairs x ⊆ mixed x.hull := by
    intro q m
    obtain ⟨o,n,rfl⟩ := List.mem_map.mp m
    obtain ⟨s,k,e⟩ := List.mem_filterMap.mp n
    obtain ⟨b,l⟩ := Log.group k
    obtain ⟨_,_,_,_,_,_,_,_,_,_,pair⟩ := ((files.facts b _ l).owner o e).2.lines
    exact pair.mixed
  obtain ⟨ys,perm,sl⟩ := List.subperm_iff.mp (a.simplePairs.subperm sub)
  rwa [sl.eq_of_length (a.countPairs.trans perm.length_eq.symm)]

theorem Catalog.bypasses {qs rs H} (a : Catalog p x I G u) (run : Joined p qs rs H)
    (body : Assembled x h) (files : Log.Files x h) : x.Bypasses := by
  have ok := installed_owned a.surviving (zs:=p.jobs) (fun _ m => a.retained.witness run body files m)
  rw [← a.jump] at ok
  exact ok

theorem Catalog.logical {qs rs H} (a : Catalog p x I G u) (run : Joined p qs rs H)
    {old : Data} {A : Inputs} {K : Finset Point}
    (prior : ∀ᶠ t in levels, Certificate t (painted t A K) old)
    (renew : ∀ᶠ t in levels, Renewal p old x (painted t A K) (painted t I G) t)
    (layout : Layout x z v ps h) (ok : Hull.Ready z v ps h) (legal : I.Legal)
    {tab : IncidentTable} (hits : HitIndex x tab) (full : HitBalance.Complete x tab)
    (order : PublicOrder x.hull I u)
    (rim : ∀ᶠ t in levels, ∃ l m n : List Loc, x.hull = l ++ m ++ n ∧
      (painted t I G).visible = l.map (Loc.eval t) ++ m.map (Loc.eval t) ++ n.map (Loc.eval t)) :
    Logical x I G u := by
  have graph := layout.graph ok
  have files := layout.files
  have cuts (b : Bool) : ((x.cuts b).map Cut.addr).Nodup := by
    have full := (layout.assemble ok).unique
    simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append,List.flatMap_append] at full
    apply (Cut.addr_sub _).nodup
    cases b
    · exact full.1.2.1.1
    exact full.1.2.1.2.1
  have geom : ∀ᶠ t in levels, Certificate t (painted t I G) x ∧
      ∀ b, (x.cuts b).length ≤ (x.lane b).length := by
    filter_upwards [a.geometry,run.sound,prior,renew,rim,TieBookWrapper.padded legal G,tests I.points,
      layout.marks.owners,layout.marks.bracket_at] with t data sound before cover arc pad test owners brackets
    obtain ⟨nested,pool,lane,dirs⟩ := data
    have shape : Shape x I (painted t I G) t := ⟨nested,pool,lane,arc⟩
    have pr := shape.project graph pad test
    have facts := cover.directions before sound
    refine ⟨⟨?_,shape.visible,?_,Or.inl (layout.stamps.linked files),?_⟩,?_⟩
    · intro b
      obtain ⟨f,spaced⟩ := facts b
      refine ⟨lane b,f.valid,f.active,f.apart,owners b,layout.marks.pool b,
        cover.strictLocal before sound b,brackets b,a.polarity b,?_,dirs b,spaced⟩
      intro s m o e
      have hit := (((files.facts _ _ m).owner _ e).2.correct pr).2
      rw [a.polarity b s m] at hit
      exact hit
    · rw [← pr.edges]
      have perm := (a.pairs files).map (evalEdge t)
      rw [ownerPairs,List.map_map] at perm
      exact perm
    · intro s m o e
      obtain ⟨b,n⟩ := Log.group m
      exact (((files.facts b _ n).owner _ e).2.correct pr).1
    intro b
    have bound := (facts b).1.length
    rwa [← lane b,List.length_map] at bound
  obtain ⟨_,⟨cert,count⟩,pad⟩ := (geom.and (TieBookWrapper.padded legal G)).exists
  refine ⟨legal,a.src,a.names,order,count,a.capacity,a.bypasses run (layout.assemble ok) files,⟨?_,?_⟩,
    HitBalance.oriented cuts cert.bare pad.legal hits full,geom.mono fun _ g => g.1⟩
  · exact fun b s m => (files.facts b s m).span
  exact fun b s m => (files.facts b s m).tree.reach

end DCH.Unified.Merger.DisjointCoreBack
