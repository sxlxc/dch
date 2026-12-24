module
public import DCH.Unified.Merger.PhysMergerFinal.Decode.Read
import Mathlib.Tactic

/-! Reduce one binary turn to a single chunk. Only a selected turn
frees memory. Every pointer outside the consumed part remains unchanged. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Decode
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine
open FingerTree24Mut (Step)

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)} {s v : State} {g h f : Heap} {b : Bool}
  {z : SiteData} {p q : Word} {j : Job S T H} {d : BandJob} {i : ℕ}
open GuardWindowBridge Schedule
variable {e f' : EdgeEquality S T H}
  {js more : List (Job S T H)} {os xs ys : List Op}
  {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
open Mixed.Sweep (Item sites)
variable {items : List (Item S T H)} {ds es : List Signal}
  {done : List SiteData} {prior fresh : List Event} {base frame : Heap}
open DisjointCoreBack
open Mixed.Sweep (added)
variable {x : Data} {t : State} {item : Item S T H}
  {a c k : ℕ} {loc : Point → Loc}
open DCH.Unified.JoinDelete

variable {o u : Signal} {as₀ bs₀ cs₀ : List Signal} {cs : List (List Signal)}
  {l r w : Word} {i₀ i₁ i₂ : Fin R_tp}
variable {i₃ i₄ : Fin R_tp}

variable {cs' : List (List Signal)} {cmd : Cmd}

def Reduced (cmd : Cmd) (s : State) (o : Signal) (cs cs' : List (List Signal)) : Prop :=
  ∃ t, cmd.exec s = some t ∧ Stacked t.heap cs' ∧ t.reg highHead = stackTop cs' ∧
    saved t = Function.update (saved s) (arg 3) (s.reg afterTurn) ∧
    Away s.heap t.heap (o :: cs.flatten) ∧ t.heap.keys = s.heap.keys \ o.spare.toList.toFinset

theorem Reduced.finish {xs ys : List Signal} {rest : List (List Signal)} {n : Reg}
    (go : cmd.exec s = some ⟨s.reg,g⟩)
    (ch : Chunk g (stackTop rest) xs) (stack : Stacked s.heap rest)
    (head : s.reg n = start xs .nil)
    (write : Away s.heap g (o::ys))
    (keys : g.keys = s.heap.keys \ o.spare.toList.toFinset)
    (nd : (names ((o::ys) ++ rest.flatten)).Nodup)
    (eq : cs.flatten = ys ++ rest.flatten) :
    Reduced (.seq cmd (roll n)) s o cs (xs::rest) := by
  obtain ⟨t,run,hp,pos,bank⟩ := roll_exec ⟨s.reg,g⟩ n
  rw [names,List.map_append,List.nodup_append'] at nd
  refine ⟨t,seq_exec go run,?_,pos.trans head,bank,?_,by rw [hp];exact keys⟩
  · rw [hp]
    exact ⟨ch,write.stack stack nd.2.2⟩
  rw [hp,eq]
  exact write.mono (show names (o::ys) ⊆ names ((o::ys) ++ rest.flatten) from by
    rw [names,names,List.map_append];exact fun _ m => List.mem_append_left _ m)

theorem binary_exec
    (stack : Stacked s.heap (ds::es::cs))
    (nd : (names (o::(ds::es::cs).flatten)).Nodup)
    (top : s.reg highHead = start ds .nil)
    (zero' : s.reg zero = .nil) (ptr : s.reg cur = .ptr o.addr)
    (rd : s.heap.lookup o.addr = some (o.row p)) (nil : o.row p 6 = .nil)
    (flag' : s.reg kind = o.row p 2)
    (ok : step o (ds::es::cs) = some cs') :
    Reduced binary s o (ds::es::cs) cs' := by
  obtain ⟨first,next,rest⟩ := stack
  obtain ⟨t,read,hp,bank,h₀,l₀,h₁,l₁,parent,after_,tag_⟩ := peek_exec first next top
  have hd : t.reg cur = .ptr o.addr := (congrFun bank (arg 3)).trans ptr
  have z : t.reg zero = .nil := (congrFun bank (arg 9)).trans zero'
  rw [←hp] at first next rest rd
  have eq : (ds::es::cs).flatten = (ds ++ es) ++ cs.flatten := by simp
  rw [eq,←List.cons_append] at nd
  have parts := nd
  rw [names,List.map_append,List.nodup_append',List.map_cons,List.nodup_cons] at parts
  let check : Cmd := .ifEq kind zero (.seq select (roll highHead)) (.seq invert (roll lowHead))
  suffices Reduced check t o (ds::es::cs) cs' by
    obtain ⟨u,run,result,heads,ports,changes,domain⟩ := this
    exact ⟨u,seq_exec read run,result,heads,by rw [ports,bank,after_],
      by rw [←hp];exact changes,by rw [←hp];exact domain⟩
  have first' := first.ne
  have next' := next.ne
  cases o with
  | prior => contradiction
  | turn op =>
    cases op with
    | pause => contradiction
    | select i =>
      cases Option.some.inj ok
      have active : t.reg kind = t.reg zero := (tag_.trans flag').trans z.symm
      obtain ⟨g,go,post,away,keys⟩ := select_exec (i:=i) first next parts.1.2 parts.1.1
        (Finmap.mem_of_lookup_eq_some rd) h₀ l₀ h₁ l₁ parent z hd
      have head : t.reg highHead = start (ds ++ es) .nil := by
        rw [h₀];cases ds with
        | nil => contradiction
        | cons => rfl
      unfold Reduced check
      simp only [Step.exec,active,ite_true]
      have done := Reduced.finish go post rest head away
        (by rw [keys];ext j;simp [Signal.spare,Op.spare,and_comm]) nd eq
      simpa only [Reduced,Step.exec] using done
    | invert d =>
      cases Option.some.inj ok
      have active : t.reg kind ≠ t.reg zero := by
        rw [tag_,flag',z];change Word.ptr d.lo.addr ≠ .nil;simp
      obtain ⟨g,go,post,edit⟩ := invert_exec (d:=d) (q:=p) first next parts.1.2 parts.1.1 rd
        h₀ l₀ h₁ l₁ parent z hd
      have head : t.reg lowHead = start (es ++ .turn (.invert d)::ds) .nil := by
        rw [h₁];cases es with
        | nil => contradiction
        | cons => rfl
      unfold Reduced check
      simp only [Step.exec,ite_eq_right active]
      have done := Reduced.finish go post rest head edit.away
        (by simpa [Signal.spare,Op.spare] using edit.keys) nd eq
      simpa only [Reduced,Step.exec] using done


end DCH.Unified.Merger.PhysMergerFinal.Start.Decode
