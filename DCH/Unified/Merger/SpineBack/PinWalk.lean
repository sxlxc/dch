module
public import DCH.Unified.Merger.SpineBack.PinEffect
import DCH.Unified.Merger.SpineBack.PinRegisters
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}

open Pin
variable {s y : Machine} {v : Loc} {z : SiteData} {vs more : List Loc} {zs l post : List SiteData}

def body : Pin.Program := ifEq 19 21 (rCopy 16 18)
  (.seq 20 (savePin.toRoutine 20) (.seq 20 Pin.tick (jump.toRoutine 20)))
def walkPins : Pin.Program := repeatWhileNeq 18 16 20 body
def timePins (n : ℕ) := (Pin.rate+16)*n+5

abbrev AtPins (s : Machine) (vs more : List Loc) (zs post : List SiteData) :=
  Cursor s (Ends.first more) .nil (ptr post) (vs ++ more) (zs ++ post)

theorem again {n : ℕ} {u t : Machine} (ne : s.reg 18 ≠ s.reg 16) (nz : s.reg 19 ≠ s.reg 21)
    (save : (savePin.toRoutine 20).Runs s u 3 s.size)
    (go : Pin.tick.Runs u y Pin.rate u.size) (step : (jump.toRoutine 20).Runs y t 5 y.size)
    {a} (run : walkPins.Runs t a (timePins n) t.size) :
    walkPins.Runs s a (timePins (n+1)) s.size := by
  have iter : body.Runs s t (3+1+(Pin.rate+1+5)+1) s.size :=
    (ifEq_false nz (Routine.seq_runs 20 save (Routine.seq_runs 20 go step))).mono le_rfl
      (max_le le_rfl (max_le le_rfl (max_le save.output_size
        (go.output_size.trans save.output_size))))
  exact (whileNeq_step ne iter run).mono (by rw [timePins,timePins,Nat.mul_succ];omega)
    (by have := iter.output_size;omega)

theorem walkRun (live : LiveGraph x r base g tab) (m : Cross.Model τ A I x c)
    (sv : Survey x r g τ c) (n : ℕ)
    (path : Track x d vs more) (chain : spine x = l ++ (zs ++ post))
    (st : Pin.State x g h) (ends : CutEndpoints x h) (sp : Split s.heap h f)
    (cur : AtPins s vs more zs post) (fuel : vs.length + zs.length ≤ n) :
    ∃ t k, walkPins.Runs s t (timePins n) s.size ∧ Split t.heap k f ∧
      Pin.State x g k ∧ CutEndpoints x k ∧ Result x τ c h k vs zs := by
  induction n generalizing l vs zs h s with
  | zero =>
    obtain rfl : vs = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨s,h,(whileNeq_done (cur.lane.trans cur.tape.symm)).mono (by unfold timePins;omega)
      le_rfl,sp,st,ends,fun _ _ => rfl,id,by simp⟩
  | succ n ih =>
    cases vs with
    | nil =>
      exact ⟨s,h,(whileNeq_done (cur.lane.trans cur.tape.symm)).mono (by unfold timePins;omega)
        le_rfl,sp,st,ends,fun _ _ => rfl,id,by simp⟩
    | cons v vs =>
      have nd := (laneUnique live.graph d).sublist (path.sub.map Loc.addr)
      simp only [List.cons_append,List.map_cons,List.map_append] at nd
      have ne : s.reg 18 ≠ s.reg 16 := by
        rw [cur.lane,cur.tape];exact beforeStop (l:=[]) nd
      cases zs with
      | nil =>
        have eq : s.reg 19 = s.reg 21 := cur.site.trans cur.head.symm
        have one : body.Runs s (s.put 18 (s.reg 16)) 2 s.size :=
          (ifEq_true eq (rCopy_runs s 16 18)).mono le_rfl (max_le le_rfl le_rfl)
        have halt : (s.put 18 (s.reg 16)).reg 18 = (s.put 18 (s.reg 16)).reg 16 := rfl
        exact ⟨_,_,(whileNeq_step ne one (whileNeq_done halt)).mono
          (by unfold timePins;omega) (max_le (max_le le_rfl le_rfl) (max_le le_rfl le_rfl)),
          sp,st,ends,fun _ _ => rfl,id,by simp⟩
      | cons z zs =>
        have un := unique live
        simp only [Extract.addresses,chain,List.map_append,List.cons_append,List.map_cons] at un
        have nz : s.reg 19 ≠ s.reg 21 := by rw [cur.site,cur.head];exact beforeStop un
        obtain ⟨pre,raw,cut,hop⟩ := path.step [] v vs rfl
        have start : Cursor s (Ends.first more) .nil (ptr post) (v::raw) (z::(zs++post)) :=
          ⟨cur.tape,cur.root,cur.lane,cur.site,cur.nil,cur.head⟩
        obtain ⟨u,save,heap,ready,tag,saved⟩ := savePinRuns live st.toMask sp cut start
        obtain ⟨y,go,out⟩ := tick_runs live sv st (heap.symm ▸ sp) cut (l:=l) (zs:=zs++post) chain ready
        obtain ⟨tag',saved'⟩ := tickSaved go
        have tag := tag'.trans tag
        have saved := saved'.trans saved
        simp only [List.length_cons] at fuel
        unfold Outcome at out
        split at out
        · rename_i past
          have part : Split y.heap h f := (out.2.trans heap).symm ▸ sp
          have ptr : y.reg 18 = .ptr v.addr := out.1.lane
          have now : AtPins y (v::vs) more zs post :=
            ⟨out.1.tape,out.1.root,ptr,out.1.site,out.1.nil,out.1.head⟩
          obtain ⟨a,k,run,q,b,e,res⟩ := ih (l:=l++[z]) (zs:=zs) path (by simpa using chain)
            st ends part now (by simp only [List.length_cons];omega)
          exact ⟨_,_,again ne nz save go (jumpPast (ptr.trans saved.symm)) run,q,b,e,skipSite sv path past res⟩
        rename_i before
        have mv : v ∈ x.lane d := by simp [cut]
        have mz : z ∈ spine x := by simp [chain]
        obtain ⟨next_,p,pin,off⟩ := mark_ok live st sp mv mz τ c
        have p : Split y.heap (mark x τ c h v z) f := by rw [out.2,heap];exact p
        have ep := markEnds live ends (inAll mv) off
        obtain ⟨t,step,hp,now⟩ := jumpRuns live m next_.toMask ep p cut hop out.1 saved tag
        obtain ⟨a,k,run,q,b,e,res⟩ := ih path.tail chain next_ ep
          (hp.symm ▸ p : Split t.heap _ f) now (by simp only [List.length_cons];omega)
        exact ⟨_,_,again ne nz save go step run,q,b,e,
          nextVertex live sv path chain (lt_of_not_ge before) pin off res⟩

end DCH.Unified.Merger.SpineBack
