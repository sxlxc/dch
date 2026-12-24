module

public import DCH.Merger.Machine.ReplaceTurnRows

/-! Read back the projected records. Public handles, source coordinates, links and visible neighbors survive at their original addresses. Private rooms are cleared before the opposite directory is written. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean ClipAccess
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Switch
variable {h : Storage} {root : ℕ} {xs : List Cell} {u w : Cell}

open Startup Startup.Source
open Reclaim (Keeps)
variable {u : Layout} {q : Point} {c : Cell} {i j : ℕ}
local notation "N" => I.left.length+I.right.length

theorem lookup {z : Write} {rs : List Write} (m : z∈rs)
    (ok : ∀x∈rs,x.1=z.1 → x.2=z.2) :
    (pack rs).ret.lookup z.1=some z.2 := by
  induction rs with
  | nil => cases m
  | cons a rs ih =>
    obtain ⟨i,x⟩ := a
    simp only [pack,TimeM.ret_bind,TimeM.ret_pure]
    by_cases e : z.1=i
    · have same : x=z.2 := ok _ List.mem_cons_self e.symm
      rw [e,same]
      simp
    · rw [Finmap.lookup_insert_of_ne _ e]
      apply ih
      · exact (List.mem_cons.mp m).resolve_left (fun eq => e (congrArg Prod.fst eq))
      · exact fun a ma => ok a (.tail _ ma)

namespace Paths
local notation "k" => TimeM.ret (project u h)

theorem preserved (v : Paths u I h) (m : i∈u.owned) : Keeps h k i := by
  have agree : ∀x∈(logRows u h).ret,x.1=(copy h i).1 → x.2=(copy h i).2 := by
    intro x mx
    rcases v.entries _ mx with ⟨j,_,rfl⟩|⟨p,mp,g,rfl⟩
    · intro e
      change j=i at e
      rw [e]
    · exact fun e => False.elim (v.primary.private_ _ mp g ((show u.room p g=i from e).symm ▸ m))
  have hit := lookup (v.held m) agree
  obtain ⟨r,lk⟩ := Option.isSome_iff_exists.mp
    (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp (v.primary.rows m)))
  unfold copy at hit
  simp only [lk,Option.getD_some] at hit
  exact hit.trans lk.symm

theorem cleared (v : Paths u I h) (m : q∈u.coords) (g : Bool) :
    (k).lookup (u.room q g)=some (roomWrite u q g).2 := by
  apply lookup (v.rooms m g)
  intro x mx
  rcases v.entries _ mx with ⟨j,mj,rfl⟩|⟨p,mp,f,rfl⟩
  · intro e
    change j=u.room q g at e
    exact (v.primary.private_ _ m g (e ▸ mj)).elim
  · intro e
    obtain ⟨rfl,rfl⟩ := v.primary.unique _ mp _ m _ _ e
    rfl

theorem base (v : Paths u I h) : u.Base I k := by
  have tab := Reclaim.sources (root:=u.root) (l:=u.l) (r:=u.r) (A:=u.A) (B:=u.B) (es:=u.es)
    (fun _ m => v.preserved m)
  have after : u.Primary I k := by
    apply v.primary.stable
    refine ⟨?_,tab.body,tab.handle⟩
    intro i m f _
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact tab.entry.word f
    · exact tab.left.word f
    · exact tab.right.word f
  refine ⟨after.ready,⟨?_,?_,?_,after.unique⟩,after.private_,after.incoming,after.hidden,after.shown⟩
  · intro p m
    refine ⟨((v.preserved (v.primary.position m).1).word 7).trans (v.next _ m),?_,?_,?_⟩
    · rw [FingerTree.Code.read,v.cleared m true]
      rfl
    · intro g _
      rw [FingerTree.Code.read,v.cleared m g]
      cases g <;> rfl
    · intro _ _ e
      cases e
  · intro p m f ne
    rw [FingerTree.Code.read,v.cleared m true]
    simp [roomWrite,blank,ne]
  · intro p m f _
    rw [FingerTree.Code.read,v.cleared m false]
    rfl

end Paths

end Switch

end DCH.Merger.Physical.PaperReplace
