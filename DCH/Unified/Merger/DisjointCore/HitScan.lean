module
public import DCH.Unified.Merger.DisjointCore.HitStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Hits
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

variable {s : Mem} {x : Data} {root : ℕ} {h g f : Heap} {vs : Finset Loc}
  {tab : IncidentTable} {xs : List Loc}


open Placement


def process : TieBookWrapper.Code := .seq 8 ((side false).toRoutine 8)
  (.seq 8 ((side true).toRoutine 8) (rRead 0 1 0))
def scan := repeatWhileNeq 0 8 8 process

variable {z : SiteData} {p q : Word} {os acc rest : List SiteData}

theorem process_runs (graph : Graph x root h) (seed : Seed x)
    (a : Placement h g x.all.toFinset (table x tab (log acc)))
    (sp : Split s.heap g f) (m : z ∈ x.both) (rd : h.lookup z.addr = some (siteRow z p q))
    (cur : s.reg 0 = .ptr z.addr) (nil : s.reg 8 = .nil)
    (eq : x.both = (acc ++ [z]) ++ rest) :
    ∃ t k, process.Runs s t 83 s.size ∧ Split t.heap k f ∧
      Placement h k x.all.toFinset (table x tab (log (acc++[z]))) ∧ t.reg 0 = q ∧ preserved s t := by
  have room (v) (n : v ∈ x.all) : (push (push (log acc) z false) z true v).length ≤ 4 := by
    have h := seed.capacity v n
    rw [eq,append,List.length_append] at h
    rw [snoc];omega
  have before (v) (n : v ∈ x.all) : (push (log acc) z false v).length ≤ 4 := by
    have h := room v n
    rw [push,List.length_append] at h
    omega
  obtain ⟨y,k,go,part,b,hd,keep⟩ := side_runs false graph seed a sp m rd cur nil before
  obtain ⟨w,j,run,out,c,top,save⟩ := side_runs true graph seed b part m rd (hd.trans cur)
    (keep.1.trans nil) room
  rw [snoc] at c
  have path := out.read (internal graph c (.inr (List.mem_flatMap.mpr
    ⟨_,m,by simp [SiteData.ids]⟩)) rd)
  have read := rRead_runs w 0 1 0 (top.trans (hd.trans cur)) path
  have sz := go.output_size
  have sz' := run.output_size
  exact ⟨_,_,(Routine.seq_runs 8 go (Routine.seq_runs 8 run read)).mono le_rfl (by omega),
    out,c,rfl,keep.trans save⟩

theorem scan_runs (graph : Graph x root h) (seed : Seed x)
    (a : Placement h g x.all.toFinset (table x tab (log acc)))
    (sp : Split s.heap g f) {b : Bool} {ys : List SiteData} (e : x.archive b = ys ++ os)
    (eq : x.both = acc ++ os ++ rest)
    (cur : s.reg 0 = cursor os) (nil : s.reg 8 = .nil) :
    ∃ t k, scan.Runs s t (85*os.length+1) s.size ∧ Split t.heap k f ∧
      Placement h k x.all.toFinset (table x tab (log (acc++os))) ∧
      preserved s t := by
  induction os generalizing s g acc ys with
  | nil => rw [List.append_nil];exact ⟨_,_,whileNeq_done (cur.trans nil.symm),sp,a,rfl,rfl,rfl⟩
  | cons z os ih =>
    have m : z ∈ x.both := by
      have n : z ∈ x.archive b := by simp [e]
      cases b
      · exact List.mem_append_left _ n
      exact List.mem_append_right _ n
    have len : ys.length < (x.archive b).length := by simp [e]
    have at_ : (x.archive b)[ys.length] = z := by simp [e]
    have next_ : next ((x.archive b).map SiteData.addr) ys.length = cursor os := by
      rw [e,List.map_append,next,cursor,front,List.getElem?_append_right (by simp)]
      simp [List.head?_eq_getElem?]
    have rd := ((graph.resident b).rows ys.length len).1
    rw [at_,next_] at rd
    change s.reg 0 = .ptr z.addr at cur
    obtain ⟨y,k,go,p,u,hd,save⟩ := process_runs graph seed a sp m rd cur nil
      (rest:=os++rest) (by simp [eq])
    obtain ⟨t,g',run,j,v,keep⟩ := ih u p (ys:=ys++[z]) (by simp [e]) (by simp [eq]) hd (save.1.trans nil)
    simp only [List.append_assoc,List.singleton_append] at v
    have sz := go.output_size
    exact ⟨t,g',(whileNeq_step (by simp [cur,nil]) go run).mono
      (by simp only [List.length_cons];omega) (by omega),j,v,save.trans keep⟩

def fill := Routine.seq 8 ((beginScan false).toRoutine 8) (.seq 8 scan
  (.seq 8 ((beginScan true).toRoutine 8) scan))

theorem fill_runs (graph : Graph x root h) (seed : Seed x)
    (a : Placement h g x.all.toFinset tab) (blank : ∀ v ∈ x.all, (tab v).hitSites = noHits)
    (sp : Split s.heap g f) (cur : s.reg 9 = .ptr root) (nil : s.reg 8 = .nil) :
    ∃ t k, fill.Runs s t (85*x.both.length+7) s.size ∧ Split t.heap k f ∧
      Placement h k x.all.toFinset (table x tab (log x.both)) ∧ preserved s t := by
  obtain ⟨y,one,p,hd,save⟩ := begin_runs false graph a sp cur
  obtain ⟨z,k,two,q,b,kept⟩ := scan_runs (os:=x.archive false) graph seed
    (tab:=tab) (acc:=[]) (by rw [empty blank];exact a) p
    (b:=false) (ys:=[]) rfl (rest:=x.archive true) rfl hd (save.1.trans nil)
  have ok := save.trans kept
  obtain ⟨w,three,j,top,keep⟩ := begin_runs true graph b q (ok.2.1.trans cur)
  obtain ⟨t,g',four,part,layout,done_⟩ := scan_runs (os:=x.archive true) graph seed b j
    (b:=true) (ys:=[]) rfl (rest:=[]) (List.append_nil _).symm top ((ok.trans keep).1.trans nil)
  have sz := one.output_size
  have sz' := two.output_size
  have sz'' := three.output_size
  rw [Data.both,List.length_append]
  exact ⟨_,_,(Routine.seq_runs 8 one (Routine.seq_runs 8 two (Routine.seq_runs 8 three four))).mono
    (by omega) (by omega),part,layout,(ok.trans keep).trans done_⟩

end DCH.Unified.Merger.DisjointCore.Hits
