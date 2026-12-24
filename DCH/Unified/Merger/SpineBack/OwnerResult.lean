module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.SpineBack.Owners
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

open Cross ArchivePath Extract
open DisjointCoreFront (owners)

variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}


theorem ownerRun (live : ViewGraph x r base g tab) (logic : BareLogical x I G u) (m : Model τ A I x c)
    {s : Mem} {l zs post : List SiteData} (chain : spine x = l ++ (zs ++ post))
    (mask : Mask g h (schedule x)) (sp : Split s.heap h f) (links : SitesLinked x h)
    (cur : s.reg 1 = ptr (zs ++ post)) (stop : s.reg 0 = ptr post)
    (nil : s.reg 2 = .nil) (zero : s.reg 3 = .scalar 0)
    (frame : OwnerFrame x tab h zs) :
    ∃ t k, ownerCode.Runs s t (66*zs.length+1) s.size ∧ Split t.heap k f ∧
      Final x g h k ∧ Written x tab k := by
  induction zs generalizing s h l with
  | nil =>
    refine ⟨_,_,whileNeq_done (cur.trans stop.symm),sp,⟨mask,fun _ _ => rfl⟩,?_⟩
    intro o mo
    obtain ⟨row,rd,a⟩ := frame o mo true (by simp) (by simp)
    obtain ⟨_,lk,b⟩ := frame o mo false (by simp) (by simp)
    cases Option.some.inj (rd.symm.trans lk)
    exact ⟨row,rd,a,b⟩
  | cons z zs ih =>
    change s.reg 1 = .ptr z.addr at cur
    have nd := unique live.origin.choose_spec.1
    simp only [addresses,chain,List.map_append,List.cons_append,List.map_cons] at nd
    have ne : s.reg 1 ≠ s.reg 0 := by rw [cur,stop];exact beforeStop nd
    obtain ⟨y,h',go,part,a,p,nxt,n,w,eq,repair⟩ := Touch.advance_runs live logic m mask sp links
      (p:=l) (q:=zs++post) chain cur nil zero
    have next : OwnerFrame x tab h' zs := by
      intro o mo side miss other
      obtain ⟨row,rd,lo,hi⟩ := repair o mo (by
        intro no
        have avoid (b : Bool) (v) (mv : v ∈ z::zs) : target tab b v ≠ some o.addr := by
          rcases List.mem_cons.mp mv with rfl|m
          · exact no b
          by_cases e : b = side
          · exact e.symm ▸ miss v m
          have opp : b = !side := by cases b <;> cases side <;> first | rfl | contradiction
          exact opp.symm ▸ other v m
        obtain ⟨row,rd,one⟩ := frame o mo true (avoid _) (avoid _)
        obtain ⟨_,lk,two⟩ := frame o mo false (avoid _) (avoid _)
        cases Option.some.inj (rd.symm.trans lk)
        exact ⟨row,rd,one,two⟩)
      exact ⟨row,rd,by cases side;exact hi;exact lo⟩
    obtain ⟨t,k,run,out,b,done_⟩ := ih (l:=l++[z]) (by simpa using chain) a.toMask part p nxt
      (eq.trans stop) n w next
    exact ⟨_,_,(whileNeq_step ne go run).mono (by rw [List.length_cons];omega)
      (by have := go.output_size;omega),out,⟨b.toMask,fun i j => (b.off _ j).trans (a.off _ j)⟩,done_⟩

end DCH.Unified.Merger.SpineBack
