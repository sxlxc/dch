module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinOld
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecDepth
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
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
namespace Exposure
open DisjointCoreCreate.Relabel (Links loc)
open SpineFront
variable {x : Data} {i : ℕ} {d : Bool} {v : Loc} {links : Links}

theorem transfer (lane : ∀ d, x.lane d = (job.data.lane d).map (loc links))
    (same : ∀ v, (loc links v).shortcut = v.shortcut) (m : Deep x i) : Deep job.data i := by
  obtain ⟨d,pre,l,v,r,tail,eq,rfl,left,center,right⟩ := m
  rw [lane] at eq
  obtain ⟨ps,ys,cut,_,rest⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨a,ys₁,rfl,rfl,rest₁⟩ := List.map_eq_cons_iff.mp rest
  obtain ⟨q,ys₂,rfl,rfl,rest₂⟩ := List.map_eq_cons_iff.mp rest₁
  obtain ⟨z,ys₃,rfl,rfl,_⟩ := List.map_eq_cons_iff.mp rest₂
  simp only [same] at left center right
  exact ⟨d,ps,a,q,z,ys₃,cut,rfl,left,center,right⟩

theorem outside (m : Deep job.data i)
    (off : i ∉ ((job.lo :: job.vs) ++ [job.hi]).map Loc.addr) :
    Deep job.x i := by
  obtain ⟨d,L,l,v,r,R,eq,rfl,p,m,q⟩ := m
  by_cases ne : d = b
  · subst d
    obtain ⟨pre,tail,old,lane⟩ := job.post.model.span
    have e : pre ++ (job.lo :: (job.vs ++ job.hi::tail)) = (L++[l])++v::r::R := by
      rw [lane] at eq
      simpa using eq
    rcases Codec.split_at e with ⟨ws,seen,fringe⟩|⟨ws,seen,fringe⟩
    · cases ws with
      | nil =>
        have e : r = job.lo := (List.cons.inj fringe).1
        exact ⟨b,L,l,v,r,job.a.pivot::job.hi::tail,by simp [old,seen,e],rfl,p,m,q⟩
      | cons a ws =>
        have e : r = a := (List.cons.inj fringe).1
        exact ⟨b,L,l,v,r,ws ++ job.lo :: job.a.pivot :: job.hi :: tail,
          by simp [old,seen,e],rfl,p,m,q⟩
    have part : ((job.lo :: job.vs) ++ [job.hi]) ++ tail = ws ++ v :: r :: R := by
      simpa using seen
    rcases Codec.split_at part with ⟨us,inside,_⟩|⟨us,suffix_,prefix_⟩
    · exact (off (List.mem_map_of_mem (by simp [inside]))).elim
    cases us using List.reverseRecOn with
    | nil =>
      have same : l = job.hi := Option.some.inj (by
        rw [prefix_] at fringe
        simpa only [List.append_nil,← List.append_assoc,List.getLast?_concat] using
          congrArg List.getLast? fringe)
      exact ⟨b,pre ++ [job.lo,job.a.pivot],l,v,r,R,by simp [old,suffix_,same],rfl,p,m,q⟩
    | append_singleton us a =>
      have same : l = a := Option.some.inj (by
        rw [prefix_,←List.append_assoc _ us [a],←List.append_assoc pre] at fringe
        simpa only [List.append_nil,← List.append_assoc,List.getLast?_concat] using
          congrArg List.getLast? fringe)
      exact ⟨b,(pre ++ [job.lo,job.a.pivot,job.hi]) ++ us,l,v,r,R,
        by simp [old,suffix_,same],rfl,p,m,q⟩
  have side : d = !b := by cases d <;> cases b <;> first | contradiction | rfl
  exact ⟨d,L,l,v,r,R,by rw [side,←job.post.model.other,←side,eq],rfl,p,m,q⟩

end Exposure

end DCH.Unified.Merger.PhysMergerFinal.Finish
