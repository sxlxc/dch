module
public import DCH.Unified.Merger.DisjointCore.PlacedOwner
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCore.Placement
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

variable {s : Mem} {x : Data} {root : ℕ} {h g f : Heap} {vs : Finset Loc}
  {tab : IncidentTable} {xs : List Loc}

def fetch : Micro := .seq (.read 0 5 5) (.read 0 1 0)
def process : TieBookWrapper.Code :=
  .seq 8 (fetch.toRoutine 8) (ifEq 5 8 (.skip _ _) (writeOwnerSlots.toRoutine 9))
def scan := repeatWhileNeq 0 8 8 process

variable {z : SiteData} {p q : Word} {os : List SiteData}

theorem process_runs (graph : Graph x root h) (a : Placement h g x.all.toFinset tab)
    (sp : Split s.heap g f) (m : z ∈ x.both) (rd : h.lookup z.addr = some (siteRow z p q))
    (cur : s.reg 0 = .ptr z.addr) (nil : s.reg 8 = .nil) :
    ∃ t k, process.Runs s t 36 s.size ∧ Split t.heap k f ∧
      Placement h k x.all.toFinset (z.owner.toList.foldl IncidentTable.assign tab) ∧
      t.reg 0 = q ∧ preserved s t := by
  have path := sp.read (internal graph a (.inr (List.mem_flatMap.mpr
    ⟨_,m,by simp [SiteData.ids]⟩)) rd)
  let y := (s.put 5 (optPtr (z.owner.map OwnerRec.addr))).put 0 q
  have ev : fetch.exec s = some y := by
    simp +decide [fetch,Step.exec,cur,path,siteRow,Store.put,y]
  have go := (Step.sound _ 8 ev).1
  have eq : y.reg 5 = optPtr (z.owner.map OwnerRec.addr) := rfl
  have empty : y.reg 8 = .nil := nil
  cases e : z.owner with
  | none =>
    have done_ : y.reg 5 = y.reg 8 := by rw [eq,e,empty];rfl
    exact ⟨y,g,(Routine.seq_runs 8 go (ifEq_true done_ (Routine.skip_runs y))).mono
      (by decide) (max_le le_rfl (max_le le_rfl le_rfl)),sp,a,rfl,rfl,rfl,rfl⟩
  | some o =>
    obtain ⟨b,n⟩ : ∃ b, z ∈ x.archive b :=
      (List.mem_append.mp m).elim (fun l => ⟨false,l⟩) (fun r => ⟨true,r⟩)
    have read : h.lookup o.addr = some (ownerRow o z.addr) ∧ ends x o := by
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp n
      exact ((graph.resident b).rows i hi).2.2.2.2 _ e
    have lk := sp.read (internal graph a (.inr (List.mem_flatMap.mpr
      ⟨_,m,by simp [SiteData.ids,e]⟩)) read.1)
    have top : y.reg 5 = .ptr o.addr := by rw [eq,e];rfl
    have ne : y.reg 5 ≠ y.reg 8 := by simp [top,empty]
    have link {v} (k : v ∈ x.all) : OwnerPath y.heap v (tab v) := follow graph a sp k
    obtain ⟨t,run,hp,_,next_,keep⟩ := writeOwnerSlots_runs top lk (link read.2.1)
      (link read.2.2.1) (link read.2.2.2.1) (link read.2.2.2.2)
    exact ⟨t,_,(Routine.seq_runs 8 go (ifEq_false ne run)).mono
      (by decide) (max_le le_rfl (max_le le_rfl le_rfl)),
      by rw [hp];exact frame a read.2 sp,assign graph a read.2,next_,keep⟩

def cursor (os : List SiteData) := front (os.map SiteData.addr)

theorem scan_runs (graph : Graph x root h) (a : Placement h g x.all.toFinset tab)
    (sp : Split s.heap g f) {b : Bool} {ys : List SiteData} (e : x.archive b = ys ++ os)
    (cur : s.reg 0 = cursor os) (nil : s.reg 8 = .nil) :
    ∃ t k, scan.Runs s t (38*os.length+1) s.size ∧ Split t.heap k f ∧
      Placement h k x.all.toFinset ((os.filterMap SiteData.owner).foldl IncidentTable.assign tab) ∧
      preserved s t := by
  induction os generalizing s g tab ys with
  | nil => exact ⟨_,_,whileNeq_done (cur.trans nil.symm),sp,a,rfl,rfl,rfl⟩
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
    obtain ⟨y,k,go,p,u,hd,save⟩ := process_runs graph a sp m rd cur nil
    obtain ⟨t,g',run,j,v,keep⟩ := ih u p (ys:=ys++[z]) (by simp [e]) hd (save.1.trans nil)
    have sz := go.output_size
    refine ⟨t,g',(whileNeq_step (by simp [cur,nil]) go run).mono
      (by simp only [List.length_cons];omega) (by omega),j,?_,save.trans keep⟩
    cases eq : z.owner <;> simpa [List.filterMap_cons,eq] using v

end DCH.Unified.Merger.DisjointCore.Placement
