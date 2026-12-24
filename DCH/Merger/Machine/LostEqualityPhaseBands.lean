module

public import Cslib.Algorithms.Lean.TimeM
public import DCH.Merger.Machine.ReplaceSelectionBudget
public import DCH.Merger.Machine.LostEqualityDraft

/-! Close a raw phase stream without appending to a linked list.
The two margins are each empty or a singleton. One tick pays for
a record operation, namely reading a tag or link, allocating a list
cell or frame, writing a record or returning from a call. Geometry
and splitter work belong to the phase pass. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open Cslib.Algorithms.Lean
open scoped Classical

variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Bnd" => SiteBand S T G
local notation "EdgeEq" => EdgeEquality S T G
local notation "End" => SiteEnd S T G

/-- The recursive call saves one frame per input band. On return,
normalize inspects the two constructors of the band. The top two
end tags determine whether to fuse or push. Both paths construct
at most one band and one list cell. -/
def pushAll {α : Type} (push : α → List α → List α) (tail_ : List α) : List α → TimeM ℕ (List α)
  | [] => do
    TimeM.tick 1
    pure tail_
  | b::bs => do
    TimeM.tick 3
    let out ← pushAll push tail_ bs
    TimeM.tick 9
    pure (push b out)

theorem push_all {α : Type} (push : α → List α → List α) (xs ys : List α) :
    (pushAll push ys xs).ret=xs.foldr push ys ∧ (pushAll push ys xs).time=12*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    simp only [pushAll,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_pure,
      TimeM.time_tick,List.foldr_cons,List.length_cons,ih.1,ih.2]
    exact ⟨trivial,by omega⟩

def prependBands := pushAll (fun b : Bnd => SiteBand.put b.normalize)

/-- The two optional margin records are formed in constant time.
Run three successive right folds, sharing the tail each time. -/
def closeBands (m : BandMargins S T G) (raw : List Bnd) : TimeM ℕ (List Bnd) := do
  TimeM.tick 10
  let suffix_ ← prependBands [] m.back
  let body ← prependBands suffix_ raw
  prependBands body m.front

theorem close_result (m : BandMargins S T G) (raw : List Bnd) :
    (closeBands m raw).ret=m.close raw ∧ (closeBands m raw).time≤12*raw.length+37 := by
  have l : m.front.length≤1 := by unfold BandMargins.front;split <;> simp
  have r : m.back.length≤1 := by unfold BandMargins.back;split <;> simp
  simp only [closeBands,BandMargins.close,SiteBand.fuse,List.foldr_append,TimeM.ret_bind,TimeM.time_bind,
    TimeM.time_tick,prependBands,(push_all _ _ _).1,(push_all _ _ _).2]
  exact ⟨trivial,by omega⟩

/-- References to site ends are carried by the emitted bands. -/
structure SiteRequest (S T : Finset Point) (G : Finset Shortcut) where
  stop_ : SiteEnd S T G
  faces : Option (EdgeEquality S T G × EdgeEquality S T G)

def request : Bnd → Option (SiteRequest S T G)
  | .ordinary (.normal _ r) => some ⟨r,none⟩
  | .reversed (.equality e) (.equality f) => some ⟨.equality f,some (e,f)⟩
  | _ => none

/-- Cost includes the recursive frame, the two tag reads, the end
references and allocation of the request and output cons cell. -/
def readAll {α β : Type} (readOne : α → Option β) : List α → TimeM ℕ (Option (List β))
  | [] => do
    TimeM.tick 1
    pure (some [])
  | b::bs => do
    TimeM.tick 4
    let rest ← readAll readOne bs
    TimeM.tick 8
    pure (do let head ← readOne b;let tail_ ← rest;pure (head::tail_))

def readRequests := readAll (request (S:=S) (T:=T) (G:=G))

def siteRequests : {a b : End} → Sites table a b → List (SiteRequest S T G)
  | _,_,.done _ => []
  | _,_,.step (.forward _ q _ _ _) tail_ => ⟨q,none⟩::siteRequests tail_
  | _,_,.step (.reverse e f _ _) tail_ => ⟨.equality f,some (e,f)⟩::siteRequests tail_

theorem read_requests {a b : End} (ss : Sites table a b) :
    (readRequests ss.bands).ret=some (siteRequests ss) ∧
      (readRequests ss.bands).time=12*ss.records.length+1 ∧
      (siteRequests ss).length=ss.records.length := by
  unfold readRequests
  induction ss with
  | done => exact ⟨rfl,rfl,rfl⟩
  | step c s ih =>
    cases c <;> simp only [Sites.bands,Sites.records,Historical.Cell.band,siteRequests,readAll,
      TimeM.ret_bind,TimeM.ret_pure,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,
      List.length_cons,ih.1,ih.2.1,ih.2.2,request] <;> exact ⟨rfl,by omega,trivial⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
