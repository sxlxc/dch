module

public import DCH.Unified.Merger.DirectLinks.Advance
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

namespace Merge

structure Ready (h : Rows 10) (xs ys : List Site) : Prop where
  left : Input h xs
  right : Input h ys
  x : Sorted xs
  y : Sorted ys
  unique : (addresses xs ++ addresses ys).Nodup

variable {a b : Site} {xs ys us vs : List Site} {h g k : Rows 10}

theorem Ready.split (r : Ready h (a::xs) (b::ys)) :
    Ready h xs (b::ys) ∧ Ready h (a::xs) ys ∧ a.addr ≠ b.addr ∧
    (∀ i ∈ addresses xs ++ addresses ys, i ≠ a.addr ∧ i ≠ b.addr) := by
  obtain ⟨p,q,u,v,nd⟩ := r
  have p' := (show _ ∧ Input h xs from p).2
  have q' := (show _ ∧ Input h ys from q).2
  change ((a.addr :: a.cache :: addresses xs) ++ b.addr :: b.cache :: addresses ys).Nodup at nd
  rw [List.nodup_append] at nd
  obtain ⟨na,nb,d⟩ := nd
  have nl := (List.nodup_cons.mp (List.nodup_cons.mp na).2).2
  have nr := (List.nodup_cons.mp (List.nodup_cons.mp nb).2).2
  refine ⟨⟨p',q,(List.pairwise_cons.mp u).2,v,List.nodup_append.mpr
    ⟨nl,nb,fun i m => d i (.tail _ (.tail _ m))⟩⟩,⟨p,q',u,(List.pairwise_cons.mp v).2,
      List.nodup_append.mpr ⟨na,nr,fun i m j n => d i m j (.tail _ (.tail _ n))⟩⟩,
    d _ (.head _) _ (.head _),?_⟩
  intro i m
  rcases List.mem_append.mp m with l|l
  · exact ⟨fun e => (List.nodup_cons.mp na).1 (.tail _ (e ▸ l)),
      d _ (.tail _ (.tail _ l)) _ (.head _)⟩
  exact ⟨(d _ (.head _) _ (.tail _ (.tail _ l))).symm,
    fun e => (List.nodup_cons.mp nb).1 (.tail _ (e ▸ l))⟩

theorem Advance.next (z : Advance h a b xs ys g us vs) (r : Ready h (a::xs) (b::ys)) :
    Ready g us vs ∧ us.length + vs.length < (a::xs).length + (b::ys).length := by
  obtain ⟨l,m,_,away⟩ := r.split
  cases z with
  | left => exact ⟨l,by simp⟩
  | right => exact ⟨m,by simp⟩
  | @both u v =>
    have same (i) (mi : i ∈ addresses xs ++ addresses ys) :=
      patch_out (h:=h) u v (away i mi).1 (away i mi).2
    have nd := l.unique
    obtain ⟨nl,_,d⟩ := List.nodup_append.mp nd
    exact ⟨⟨l.left.move (fun _ t => same _ (List.mem_append_left _ t)),
      m.right.move (fun _ t => same _ (List.mem_append_right _ t)),l.x,m.y,
      List.nodup_append.mpr ⟨nl,(List.nodup_append.mp m.unique).2.1,
        fun i u j v => d i u j (.tail _ (.tail _ v))⟩⟩,by simp;omega⟩

theorem Advance.finish (z : Advance h a b xs ys g us vs) (r : Ready h (a::xs) (b::ys))
    (e : Effect g k us vs) : Effect h k (a::xs) (b::ys) := by
  have ax := (List.pairwise_cons.mp r.x).1
  have bys := (List.pairwise_cons.mp r.y).1
  obtain ⟨_,_,ne,away⟩ := r.split
  have out {i} (m : i ∈ support xs ys) : i ≠ a.addr ∧ i ≠ b.addr := by
    obtain ⟨u,n,rfl⟩ := List.mem_map.mp m
    apply away
    rw [← show addresses (xs ++ ys) = addresses xs ++ addresses ys from List.flatMap_append]
    exact (in_addresses _ n).1
  have na : a.addr ∉ support xs ys := fun m => (out m).1 rfl
  have nb : b.addr ∉ support xs ys := fun m => (out m).2 rfl
  cases z with
  | left lt =>
    have bound : ∀ c ∈ b::ys, a.point.1 < c.point.1 := by
      intro c m;rcases List.mem_cons.mp m with rfl|m
      · exact lt
      exact lt.trans (bys c m)
    refine ⟨e.keys,fun i m => e.other i (by simp [support] at m ⊢;tauto),e.keep,?_,
      fun c m => add (e.right _ m) (fun eq => (bound c m).ne (congrArg Prod.fst eq.symm))⟩
    intro c m
    rcases List.mem_cons.mp m with rfl|m
    · apply miss _ bound
      rw [fieldAt,e.other _ (by simp [support,ne] at na ⊢;tauto)]
      exact r.left.nil List.mem_cons_self
    exact e.left _ m
  | right lt =>
    have bound : ∀ c ∈ a::xs, b.point.1 < c.point.1 := by
      intro c m;rcases List.mem_cons.mp m with rfl|m
      · exact lt
      exact lt.trans (ax c m)
    refine ⟨e.keys,fun i m => e.other i (by simp [support] at m ⊢;tauto),e.keep,
      fun c m => add (e.left _ m) (fun eq => (bound c m).ne (congrArg Prod.fst eq.symm)),?_⟩
    intro c m
    rcases List.mem_cons.mp m with rfl|m
    · apply miss _ bound
      rw [fieldAt,e.other _ (by simp [support,ne.symm] at nb ⊢;tauto)]
      exact r.right.nil List.mem_cons_self
    exact e.right _ m
  | @both u v eq l m x y =>
    obtain ⟨keys,keep⟩ := patch_keep l m
    refine ⟨e.keys.trans keys,?_,fun i f n => (e.keep i f n).trans (keep i f n),?_,?_⟩
    · intro i n
      simp [support] at n
      exact (e.other _ (by simp [support];tauto)).trans (patch_out _ _ (by tauto) (by tauto))
    · intro c mc
      rcases List.mem_cons.mp mc with hit|mc
      · subst c
        by_cases h2 : a.point.2 = b.point.2
        · exact .inr ⟨b,.head _,(Prod.ext eq h2).symm,by simp [fieldAt,e.other _ na,patch,h2,ne]⟩
        refine .inl ⟨by simp [fieldAt,e.other _ na,patch,h2,l,x],?_⟩
        simp only [List.map_cons,List.mem_cons,not_or]
        refine ⟨fun t => h2 (congrArg Prod.snd t),?_⟩
        intro t
        obtain ⟨j,mj,ej⟩ := List.mem_map.mp t
        exact (bys j mj).ne (eq.symm.trans (congrArg Prod.fst ej.symm))
      exact add (e.left _ mc) (fun t => (ax c mc).ne (eq.trans (congrArg Prod.fst t.symm)))
    intro c mc
    rcases List.mem_cons.mp mc with hit|mc
    · subst c
      by_cases h2 : a.point.2 = b.point.2
      · exact .inr ⟨a,.head _,Prod.ext eq h2,by simp [fieldAt,e.other _ nb,patch,h2]⟩
      refine .inl ⟨by simp [fieldAt,e.other _ nb,patch,h2,m,y],?_⟩
      simp only [List.map_cons,List.mem_cons,not_or]
      refine ⟨fun t => h2 (congrArg Prod.snd t.symm),?_⟩
      intro t
      obtain ⟨j,mj,ej⟩ := List.mem_map.mp t
      exact (ax j mj).ne (eq.trans (congrArg Prod.fst ej.symm))
    exact add (e.right _ mc) (fun t => (bys c mc).ne (eq.symm.trans (congrArg Prod.fst t.symm)))

end Merge

end DCH.Unified.Merger.DirectLinks
