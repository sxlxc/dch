module
public import DCH.Unified.Merger.DisjointCore.SlotTargets
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open DisjointCoreFront
open TieBookWrapper (volume)
variable {d e : Directory} {r : ℕ} {I : Inputs} {H : Finset Point} {u : Point → ℕ} {k : ℕ}
  {h g f : Heap} {x : Data} {tab : IncidentTable}

open Tie.Book (scope mem_scope)
namespace CoreRep
variable (rep : CoreRep d r I H u k g)
include rep

theorem inj_loc : Set.InjOn u (scope I) := by
  intro p mp q mq same
  obtain ⟨a,la,pa,_⟩ := rep.locator_base p (mem_scope.mp mp)
  obtain ⟨b,lb,pb,_⟩ := rep.locator_base q (mem_scope.mp mq)
  rw [same] at la
  have eq := congrFun (Option.some.inj (la.symm.trans lb)) 0
  exact rep.base_disjoint.2 (Tie.visible_point (mem_scope.mp mp))
    (Tie.visible_point (mem_scope.mp mq)) (Word.ptr.inj (pa.symm.trans (eq.trans pb)))

theorem closed_ptrs : ∀ i row, g.lookup i = some row → ∀ j : Fin 10, ∀ a, row j = .ptr a →
    a ∈ g.keys ∨ ∃ p ∈ I.points, a = d.base p := by
  obtain ⟨x,h,t,b,l,dir,cost⟩ := rep.layout
  have old : DraftRep d r I H u k h := ⟨x,b.graph,l,⟨fun p m n => dir.outside p m
    (Finmap.mem_keys.mpr (b.placed.old (Finmap.mem_keys.mp n))),dir.inj,dir.realBase⟩,cost⟩
  intro i row lk j a ptr
  have lift (m : a ∈ h.keys) := Finmap.mem_keys.mpr (b.placed.old (Finmap.mem_keys.mp m))
  have prev {k r f} (hit : h.lookup k = some r) (p : r f = .ptr a) :=
    (old.closed_ptrs k r hit f a p).imp_left lift
  have key := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  rw [b.placed.keys,Finset.mem_union] at key
  rcases key with m|n
  · by_cases loc : ∃ v ∈ x.all, i = v.addr
    · obtain ⟨v,n,rfl⟩ := loc
      obtain ⟨_,r,rd,_⟩ := b.graph.baseRows n
      have vmem := List.mem_toFinset.mpr n
      obtain rfl := Option.some.inj (lk.symm.trans (b.placed.loc v vmem _ rd))
      by_cases e : j = 6
      · subst j
        have eq : (t v).addr = a := Word.ptr.inj ptr
        exact .inl (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (b.placed.rows _ vmem)))
      rw [pinned,Function.update_of_ne e] at ptr
      exact prev rd ptr
    by_cases ca : ∃ v ∈ x.all, i = v.cache
    · obtain ⟨v,n,rfl⟩ := ca
      obtain ⟨c,r,rd,_,anchor,_⟩ := b.graph.baseRows n
      obtain rfl := Option.some.inj (lk.symm.trans (b.placed.cache _ (List.mem_toFinset.mpr n)))
      by_cases e : j = 7
      · subst j;exact prev rd (anchor.trans ptr)
      rw [cached,Function.update_of_ne e] at ptr
      exact prev c ptr
    rw [b.placed.keep _ (Finmap.mem_keys.mp m) (fun w n =>
      ⟨fun e => loc ⟨w,List.mem_toFinset.mp n,e⟩,fun e => ca ⟨w,List.mem_toFinset.mp n,e⟩⟩)] at lk
    exact prev lk ptr
  obtain ⟨v,nv,rfl⟩ := Finset.mem_image.mp n
  obtain rfl := Option.some.inj (lk.symm.trans (b.placed.rows _ nv))
  exact .inl (Finmap.mem_keys.mpr (b.placed.old (b.targets v (List.mem_toFinset.mp nv) j _ ptr)))

theorem rep_congr_dir (same : ∀ p ∈ I.points, e.base p = d.base p) :
    CoreRep e r I H u k g := by
  obtain ⟨x,h,t,b,l,dir,cost⟩ := rep.layout
  refine ⟨x,h,t,b,l,⟨?_,?_,?_⟩,cost⟩
  · intro p m
    rw [same p m]
    exact dir.outside p m
  · intro p mp q mq eq
    exact dir.inj mp mq ((same p mp).symm.trans (eq.trans (same q mq)))
  intro v m a ma
  obtain ⟨p,eq⟩ := dir.realBase v m a ma
  exact ⟨p,eq.trans (same _ p).symm⟩

end CoreRep

end DCH.Unified.Merger.DisjointCore
