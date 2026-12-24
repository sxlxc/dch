module
public import DCH.Unified.Merger.DisjointCoreWindow.DirectPair
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

def directLoop : List (Fin 6) → Routine 35 10
  | [] => .skip _ _
  | j::js => .seq 5 (directPair j) (directLoop js)

def ownerWords (s : Wide) (js : List (Fin 6)) := js.map fun j => s.reg (ownerPort j)

variable {x y z : Data} {r : ℕ} {h g f : Heap} {tab : IncidentTable}
  {I : Inputs} {K : Finset Point} {u : Name} {s t : Wide} {js : List (Fin 6)}

theorem Stable.owner (a : Stable s t js) (j : Fin 6) :
    t.reg (ownerPort j) = s.reg (ownerPort j) := by
  apply a
  · simp [ownerPort,Fin.ext_iff];omega
  · simp [ownerPort,Fin.ext_iff];omega
  intro k _
  simp [ownerPort,headerPort,Fin.ext_iff];omega

theorem Disconnected.cons {w : Word} {ws : List Word}
    (one : Disconnected x y [w]) (rest : Disconnected y z ws) :
    Disconnected x z (w::ws) := by
  have lane : y.lane = x.lane := by rw [one.same]
  have os : owners y = owners x := by rw [one.same];rfl
  refine ⟨rest.same.trans (congrArg (fun a : Data => {a with jump := z.jump}) one.same),
    fun b i d j e => one.sub _ _ _ _ (rest.sub b i d j e),?_⟩
  intro o m hit b i d j e
  have prev := rest.sub b i d j e
  refine ⟨one.sub _ _ _ _ prev,?_⟩
  rcases List.mem_cons.mp hit with eq|more
  · exact (one.clear o m (List.mem_singleton.mpr eq) _ _ _ _ prev).2
  rw [← lane]
  exact (rest.clear o (os.symm ▸ m) more _ _ _ _ e).2

theorem directLoop_runs (a : LiveGraph x r h g tab) (l : Logical x I K u)
    (sp : Split s.heap g f) (nil : s.reg 5 = .nil) (nd : js.Nodup)
    (arg : ∀ j ∈ js, OwnerInput x (s.reg (ownerPort j))) :
    ∃ t h' g' y, (directLoop js).Runs s t (11*js.length) s.size ∧ Split t.heap g' f ∧
      g'.keys = g.keys ∧ LiveGraph y r h' g' tab ∧ Logical y I K u ∧ Stable s t js ∧
      (∀ j ∈ js, OwnerHeader x (s.reg (ownerPort j)) (t.reg (headerPort j))) ∧
      Disconnected x y (ownerWords s js) := by
  induction js generalizing x s g h with
  | nil =>
    exact ⟨s,h,g,x,Routine.skip_runs s,sp,rfl,a,l,fun _ _ _ _ => rfl,by simp,
      rfl,fun _ _ _ _ e => e,by simp [ownerWords]⟩
  | cons j js ih =>
    obtain ⟨fresh,simple⟩ := List.nodup_cons.mp nd
    obtain ⟨v,_,_,y,one,part,keys,live,logic,save,head,step⟩ :=
      directPair_runs a l sp nil j (arg j List.mem_cons_self)
    have zero : v.reg 5 = .nil := by
      rw [save _ (by decide) (by decide) (by intro k _;simp [headerPort,Fin.ext_iff];omega),nil]
    obtain ⟨t,h',g',z,more,split,dom,last,out,keep,headers,tail⟩ :=
      ih live logic part zero simple (fun k m => by
        rw [save.owner,step.same];exact arg k (.tail _ m))
    have eq : ownerWords v js = ownerWords s js := List.map_congr_left fun k _ => save.owner k
    rw [eq] at tail
    refine ⟨t,h',g',z,(Routine.seq_runs 5 one more).mono (by simp;omega)
      (max_le le_rfl one.output_size),split,dom.trans keys,last,out,?_,?_,step.cons tail⟩
    · intro k a b c
      exact (keep k a b (fun i m => c i (.tail _ m))).trans
        (save k a b (by simpa using c j List.mem_cons_self))
    intro k m
    rcases List.mem_cons.mp m with rfl|n
    · have away (i) (hi : i ∈ js) : headerPort k ≠ headerPort i := by
        intro e
        have eq : k = i := Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
        exact fresh (eq ▸ hi)
      rw [keep _ (by simp [headerPort,Fin.ext_iff];omega)
        (by simp [headerPort,Fin.ext_iff];omega) away]
      exact head
    have val := headers k n
    rw [save.owner,step.same] at val
    exact val

def ports : List (Fin 6) := [0,1,2,3,4,5]

theorem all_ports (j : Fin 6) : j ∈ ports := by fin_cases j <;> decide

end DCH.Unified.Merger.DisjointCoreWindow
